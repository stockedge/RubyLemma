import com.sun.source.tree.*;
import com.sun.source.util.*;
import javax.lang.model.element.*;
import javax.lang.model.type.*;
import javax.tools.*;
import java.nio.file.*;
import java.util.*;

final class Analyze {
    public static void main(String[] args) throws Exception {
        var compiler = ToolProvider.getSystemJavaCompiler();
        var diagnostics = new DiagnosticCollector<JavaFileObject>();
        try (var files = compiler.getStandardFileManager(diagnostics, Locale.ROOT, null)) {
            var task = (JavacTask) compiler.getTask(null, files, diagnostics,
                List.of("-proc:none", "--release", "21", "-encoding", "UTF-8", "-classpath", args[1]),
                null, files.getJavaFileObjects(Path.of(args[0])));
            var unit = task.parse().iterator().next();
            var positions = Trees.instance(task);
            var paths = new ArrayList<TreePath>();
            // Collect before attribution adds compiler-generated constructors and record fields.
            new TreePathScanner<Void, Void>() {
                public Void scan(Tree tree, Void v) {
                    if (tree != null && getCurrentPath() != null) {
                        long start = positions.getSourcePositions().getStartPosition(unit, tree);
                        long end = positions.getSourcePositions().getEndPosition(unit, tree);
                        if (start >= 0 && end > start) paths.add(new TreePath(getCurrentPath(), tree));
                    }
                    return super.scan(tree, v);
                }
            }.scan(unit, null);
            task.analyze();
            if (!diagnostics.getDiagnostics().isEmpty()) {
                diagnostics.getDiagnostics().forEach(d -> System.err.println(d.getCode()));
                System.exit(2);
            }
            for (var path : paths) {
                var tree = path.getLeaf();
                var type = positions.getTypeMirror(path);
                var symbol = positions.getElement(path);
                if (type != null && type.getKind() == TypeKind.ERROR)
                    throw new IllegalArgumentException("unresolved type");
                if ((tree instanceof IdentifierTree || tree instanceof MemberSelectTree ||
                     tree instanceof MethodInvocationTree) && symbol == null)
                    throw new IllegalArgumentException("unresolved name");
                var start = positions.getSourcePositions().getStartPosition(unit, tree);
                var end = positions.getSourcePositions().getEndPosition(unit, tree);
                String owner = symbol == null ? "" : symbol.getEnclosingElement() instanceof PackageElement pkg
                    ? pkg.getQualifiedName() + "." + symbol : symbol.getEnclosingElement() + "." + symbol;
                System.out.println(start + "\t" + end + "\t" + tree.getKind() + "\t" +
                    (type == null ? "" : type) + "\t" + owner);
            }
        }
    }
}
