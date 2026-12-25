import 'fee.dart';

Future<void> main() async {
  const js = bool.fromEnvironment('dart.library.js_interop');
  final x = int.parse('9007199254740992');
  print('precision ${x + 1}');
  if (!js) {
    final max = int.parse('9223372036854775807');
    print('overflow ${max + 1}');
  }
  const values = <int?>[
    null, -9007199254740991, -2, -1, 0, 1, 2, 99, 100, 101,
    9007199254740989, 9007199254740990, 9007199254740991, 9007199254740992
  ];
  for (final b in values) {
    for (final d in values) {
      final tariff = Tariff();
      if (d != null) tariff.extra = d;
      final trace = <String>[];
      final pending = quote(b, tariff, trace);
      trace.add('pending');
      String result;
      try {
        result = await pending;
      } on Error catch (error) {
        if (d != null || b == null ||
            !error.toString().contains('LateInitializationError')) rethrow;
        result = 'uninitialized';
      }
      trace.add('complete');
      print('$b $d ${trace.join(",")} $result');
    }
  }
}
