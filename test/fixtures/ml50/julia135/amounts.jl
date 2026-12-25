module TypedAmounts

adjust(::Missing, delta::Union{Int32,Int64}) = missing
adjust(value::Int64, delta::Int32) = value - Int64(delta)
adjust(value::Int64, delta::Int64) = value + delta

function quote_at(values::Vector{Union{Missing,Int64}}, delta::Union{Int32,Int64}, index::Int)
    adjusted = adjust.(values, delta)
    return adjusted, adjusted[index]
end

end
