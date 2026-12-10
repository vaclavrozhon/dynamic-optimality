import Challenge.Definitions
import Splay.CompilerHistory

namespace DequeSplay.RightCompiler.Pinned

def tree : BinaryTree Nat → DequeSplay.Tree
  | .nil => .nil
  | .node v a b => .node v (tree a) (tree b)

end DequeSplay.RightCompiler.Pinned
