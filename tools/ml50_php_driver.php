<?php
declare(strict_types=1);
require $argv[1];
$rows = json_decode(stream_get_contents(STDIN), true, flags: JSON_THROW_ON_ERROR);
foreach ($rows as $row) {
    [$base, $token, $key] = $row;
    if ($argv[2] === "guard") {
        if (validRow($base, $token, $key)) throw new Exception("guard accepted row");
        echo "guard\n";
        continue;
    }
    if ($argv[2] === "reverse" && !validRow($base, $token, $key)) throw new Exception("invalid generated input");
    try {
        $out = authorize($base, $token, $key);
    } catch (TypeError $e) {
        if (str_starts_with($e->getMessage(), 'charge(): Return value must be of type int, float returned')) {
            $out = 'overflow';
        } elseif (str_starts_with($e->getMessage(), 'charge(): Argument #1 ($base) must be of type int,')) {
            $out = 'type-error';
        } else {
            throw $e;
        }
    }
    echo compareToken($token), ' ', $out, "\n";
}
