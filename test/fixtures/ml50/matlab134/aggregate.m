function result = aggregate(A, B, k)
    if k < 1 || k > numel(A)
        result = "bounds";
        return
    end
    C = A * B;
    D = A .* B;
    result = compose('%.0f', [C(k), D(k), sum(C(:)), sum(D(:))]);
end
