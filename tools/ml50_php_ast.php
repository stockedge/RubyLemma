<?php
declare(strict_types=1);
require $argv[1];
$parser = (new PhpParser\ParserFactory())->createForVersion(PhpParser\PhpVersion::fromString("8.5"));
$tree = $parser->parse(file_get_contents($argv[2]));
echo json_encode($tree, JSON_THROW_ON_ERROR);
