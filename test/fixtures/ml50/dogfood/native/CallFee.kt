import java.lang.foreign.Arena
import java.lang.foreign.FunctionDescriptor
import java.lang.foreign.Linker
import java.lang.foreign.MemorySegment
import java.lang.foreign.SymbolLookup
import java.lang.foreign.ValueLayout.ADDRESS
import java.lang.foreign.ValueLayout.JAVA_INT
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.HexFormat

fun main(args: Array<String>) {
    val path = Path.of(args.single()).toRealPath()
    val amounts = generateSequence(::readLine).map { it.toUInt() }.toList()
    Arena.ofConfined().use { arena ->
        val symbol = SymbolLookup.libraryLookup(path, arena).find("ml50_fee_v1")
            .orElseThrow { NoSuchElementException("missing export ml50_fee_v1") }
        val fee = Linker.nativeLinker().downcallHandle(
            symbol, FunctionDescriptor.of(JAVA_INT, JAVA_INT, ADDRESS)
        )
        val digest = MessageDigest.getInstance("SHA-256").digest(Files.readAllBytes(path))
        println(HexFormat.of().formatHex(digest))
        val output = arena.allocate(JAVA_INT)
        for (amount in amounts) {
            output.set(JAVA_INT, 0L, 0xA5A5A5A5u.toInt())
            val status = fee.invokeWithArguments(amount.toInt(), output) as Int
            val value = output.get(JAVA_INT, 0L).toUInt()
            println("[$amount,$status,$value]")
        }
        val nullStatus = fee.invokeWithArguments(0, MemorySegment.NULL) as Int
        println("[null,$nullStatus,null]")
    }
}
