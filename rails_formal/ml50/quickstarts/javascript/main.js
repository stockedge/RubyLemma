const value = (6 * 7) - 0;
console.log(value === 42 ? "ML50_OK" : "ML50_BAD");
process.exitCode = value === 42 ? 0 : 1;
