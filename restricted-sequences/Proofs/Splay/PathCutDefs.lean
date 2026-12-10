import Splay.RelaxedNear

/-! The two fixed arms of a path permutation. The second arm is reflected both in
shape and in key names, so a right endpoint is a minimum for its own arm. -/
namespace DequeSplay.StaticPath

def below (cut : Nat) : Tree→Tree
  | .nil => .nil
  | .node k l r => if k≤cut then .node k (below cut l) (below cut r) else below cut l

def aboveFlip (cut : Nat) (f : Nat→Nat) : Tree→Tree
  | .nil => .nil
  | .node k l r => if k≤cut then aboveFlip cut f r else .node (f k) (aboveFlip cut f r) (aboveFlip cut f l)

end DequeSplay.StaticPath
