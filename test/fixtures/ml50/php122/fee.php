<?php
declare(strict_types=1);

function charge(int $base, int $extra): int {
    return $base + $extra;
}

function authorize(mixed $base, int|string|null $token, int|string $key): string {
    $fees = ["1" => 99, 1 => 7, "01" => 11, 0 => 3];
    if ($token === null) return "missing";
    if ($token == 0) return "revoked";
    if ($token !== 1) return "denied";
    if (!array_key_exists($key, $fees)) return "unpriced";
    return "paid:" . charge($base, $fees[$key]);
}

function compareToken(int|string|null $token): string {
    return (int)($token == null) . ":" . (int)($token === null);
}
