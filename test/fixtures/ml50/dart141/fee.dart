class Tariff {
  late final int extra;
}

Future<String> quote(int? base, Tariff tariff, List<String> trace) async {
  trace.add('start');
  await Future<void>.value();
  trace.add('resume');
  if (base == null) return 'missing';
  trace.add('read');
  final d = tariff.extra;
  const safe = 9007199254740991;
  if (base < 0 || base > safe || d < 0 || d > safe) return 'reject';
  if (base > safe - d) return 'reject';
  return 'quote ${base + d}';
}
