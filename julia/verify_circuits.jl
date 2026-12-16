#!/usr/bin/env julia
#=
Independent Pure-Stdlib, Zero-Float Julia Verifier (Verifier 3 of 3)
for Low-Latency Involutory MDS Diffusion Circuits.

Run:
  julia --startup-file=no julia/verify_circuits.jl
=#

const ROOT = dirname(dirname(abspath(@__FILE__)))
const DATA_DIR = joinpath(ROOT, "data")

const SPECS = [
    ("inv32_gxor_73_depth4.txt", false, 32, 73, 4),
    ("inv32_gxor_69_depth5.txt", false, 32, 69, 5),
    ("inv32_sxor_68_depth6.txt", true,  32, 68, 6),
    ("inv32_gxor_87_depth3.txt", false, 32, 87, 3),
    ("inv16_gxor_38_depth4.txt", false, 16, 38, 4),
    ("inv16_gxor_37_depth5.txt", false, 16, 37, 5),
]

function gf2_rank(rows::Vector{UInt32})::Int
    basis = UInt32[]
    pivs = UInt32[]
    for x0 in rows
        x = x0
        for j in eachindex(basis)
            if (x & pivs[j]) != UInt32(0)
                x = xor(x, basis[j])
            end
        end
        if x != UInt32(0)
            push!(basis, x)
            push!(pivs, x & (-x))
        end
    end
    return length(basis)
end

function verify_all_69_minors(M::Vector{UInt32}, N::Int)::Int
    w = N ÷ 4
    mask = (UInt32(1) << w) - UInt32(1)
    checked = 0

    # 16 1x1 block submatrices
    for rb in 0:3, cb in 0:3
        sub = UInt32[(M[rb * w + i] >> (cb * w)) & mask for i in 1:w]
        @assert gf2_rank(sub) == w "1x1 singular block ($rb,$cb)"
        checked += 1
    end

    # 36 2x2 block submatrices
    for r0 in 0:3, r1 in (r0 + 1):3, c0 in 0:3, c1 in (c0 + 1):3
        sub = UInt32[]
        for rb in (r0, r1), i in 1:w
            row = M[rb * w + i]
            lo = (row >> (c0 * w)) & mask
            hi = (row >> (c1 * w)) & mask
            push!(sub, lo | (hi << w))
        end
        @assert gf2_rank(sub) == 2 * w "2x2 singular block"
        checked += 1
    end

    # 16 3x3 block submatrices
    for r0 in 0:3, r1 in (r0 + 1):3, r2 in (r1 + 1):3
        for c0 in 0:3, c1 in (c0 + 1):3, c2 in (c1 + 1):3
            sub = UInt32[]
            for rb in (r0, r1, r2), i in 1:w
                row = M[rb * w + i]
                p0 = (row >> (c0 * w)) & mask
                p1 = (row >> (c1 * w)) & mask
                p2 = (row >> (c2 * w)) & mask
                push!(sub, p0 | (p1 << w) | (p2 << (2 * w)))
            end
            @assert gf2_rank(sub) == 3 * w "3x3 singular block"
            checked += 1
        end
    end

    # 1 full 4x4 matrix
    @assert gf2_rank(M) == N "4x4 matrix singular"
    checked += 1
    @assert checked == 69
    return checked
end

function mat_mul_gf2(A::Vector{UInt32}, B::Vector{UInt32}, N::Int)::Vector{UInt32}
    out = zeros(UInt32, N)
    for i in 1:N
        r = A[i]
        acc = UInt32(0)
        for k in 0:(N - 1)
            if ((r >> k) & UInt32(1)) != UInt32(0)
                acc = xor(acc, B[k + 1])
            end
        end
        out[i] = acc
    end
    return out
end

function mat_vec_gf2(M::Vector{UInt32}, x::UInt32, N::Int)::UInt32
    y = UInt32(0)
    for r in 1:N
        if isodd(count_ones(M[r] & x))
            y |= (UInt32(1) << (r - 1))
        end
    end
    return y
end

function nibble_weight(v::UInt32)::Int
    return Int((v & UInt32(0x000F)) != 0) +
           Int((v & UInt32(0x00F0)) != 0) +
           Int((v & UInt32(0x0F00)) != 0) +
           Int((v & UInt32(0xF000)) != 0)
end

function audit_one(fname::String, is_sxor::Bool, N::Int, exp_gates::Int, exp_depth::Int)
    path = joinpath(DATA_DIR, fname)
    gxor_gates = Tuple{Int, Int, Int}[]
    sxor_gates = Tuple{Int, Int}[]
    outs = Int[]
    perm = Int[]
    file_rows = UInt32[]

    for raw in eachline(path)
        s = strip(raw)
        if isempty(s) || startswith(s, "#")
            continue
        end
        parts = split(s)
        if parts[1] == "GATE"
            push!(gxor_gates, (parse(Int, parts[2]), parse(Int, parts[4]), parse(Int, parts[6])))
        elseif parts[1] == "OUTS"
            outs = [parse(Int, x) for x in parts[2:end]]
        elseif parts[1] == "XOR"
            push!(sxor_gates, (parse(Int, parts[2]), parse(Int, parts[3])))
        elseif parts[1] == "PERM"
            perm = [parse(Int, x) for x in parts[2:end]]
        elseif parts[1] == "ROW"
            push!(file_rows, parse(UInt32, parts[3], base=16))
        end
    end

    @assert length(file_rows) == N

    eval_circ = if is_sxor
        @assert length(sxor_gates) == exp_gates
        @assert length(perm) == N && sort(perm) == collect(0:(N - 1))
        for (d, s) in sxor_gates
            @assert 0 <= d < N && 0 <= s < N && d != s
        end
        dp = zeros(Int, N)
        for (d, s) in sxor_gates
            dp[d + 1] = max(dp[d + 1], dp[s + 1]) + 1
        end
        @assert maximum(dp) == exp_depth
        function (bits::Vector{UInt8})
            reg = copy(bits)
            for (d, s) in sxor_gates
                reg[d + 1] = xor(reg[d + 1], reg[s + 1])
            end
            return UInt8[reg[perm[i] + 1] for i in 1:N]
        end
    else
        @assert length(gxor_gates) == exp_gates
        @assert length(outs) == N
        for (k, (widx, a, b)) in enumerate(gxor_gates)
            @assert widx == N + k - 1
            @assert 0 <= a < widx && 0 <= b < widx && a != b
        end
        for o in outs
            @assert 0 <= o < N + length(gxor_gates)
        end
        dp = zeros(Int, N)
        for (_, a, b) in gxor_gates
            push!(dp, max(dp[a + 1], dp[b + 1]) + 1)
        end
        @assert maximum(dp[o + 1] for o in outs) == exp_depth
        function (bits::Vector{UInt8})
            w = copy(bits)
            for (_, a, b) in gxor_gates
                push!(w, xor(w[a + 1], w[b + 1]))
            end
            return UInt8[w[o + 1] for o in outs]
        end
    end

    M_eval = zeros(UInt32, N)
    for k in 0:(N - 1)
        ek = UInt8[i == k ? UInt8(1) : UInt8(0) for i in 0:(N - 1)]
        yk = eval_circ(ek)
        @assert eval_circ(yk) == ek "Not involutory on e_$k"
        for r in 1:N
            if yk[r] == UInt8(1)
                M_eval[r] |= (UInt32(1) << k)
            end
        end
    end

    @assert M_eval == file_rows "Evaluated matrix != file ROWs"
    identity = UInt32[UInt32(1) << (i - 1) for i in 1:N]
    @assert mat_mul_gf2(M_eval, M_eval, N) == identity "M^2 != I"
    checked = verify_all_69_minors(M_eval, N)

    extra = ""
    if N == 16
        min_bn = 99
        for x in UInt32(1):UInt32(65535)
            y = mat_vec_gf2(M_eval, x, 16)
            bn = nibble_weight(x) + nibble_weight(y)
            if bn < min_bn
                min_bn = bn
            end
        end
        @assert min_bn == 5
        extra = " | Exhaustive BN(65535)=5"
    end

    kind_str = is_sxor ? "s-XOR" : "g-XOR"
    println("[PASS] ", rpad(fname, 26), " | N=", lpad(N, 2), " | ", lpad(exp_gates, 2),
            " ", rpad(kind_str, 5), " | depth=", exp_depth, " | M^2=I | ", checked, "/69 MDS", extra)
end

println("=== VERIFIER 3 (PURE-STDLIB JULIA, ZERO-FLOAT) ===")
for (fname, is_sxor, N, exp_gates, exp_depth) in SPECS
    audit_one(fname, is_sxor, N, exp_gates, exp_depth)
end
println("ALL 6 CIRCUITS PASSED PURE-STDLIB JULIA INDEPENDENT VERIFICATION!")
flush(stdout)
