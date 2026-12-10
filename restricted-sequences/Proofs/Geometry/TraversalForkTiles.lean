import Geometry.TraversalGenPorts
import Geometry.GroupPayments

/-! A true terminal cut with two nested physical partitions. Each retained
rank is a singleton. Within each terminal subtree, all original fork
atoms are clipped to the current interval. Numeric thresholds for an
external scan may be arbitrary. -/
namespace DequeSplit.Fringe.Cut
open DequeHeights DequeSplit

def tileWidths (div : Division) : Cut → Nat → List (List Nat)
  | .empty,_ => []
  | .port l _ _ r,b => [div b (l.size+1+r.size)]
  | .node l _ _ r,b => l.tileWidths div b ++ [1] :: r.tileWidths div (b+l.fine.size+1)

def tiles (div : Division) : Cut → Nat → List Int → Tiers
  | .empty,_,_ => []
  | .port l _ _ r,b,hs => [cut (div b (l.size+1+r.size)) hs]
  | .node l _ _ r,b,hs =>
    l.tiles div b (hs.take l.fine.size) ++
      [[(hs.drop l.fine.size).headD 0]] :: r.tiles div (b+l.fine.size+1) (hs.drop (l.fine.size+1))

theorem tiles_node (div : Division) (l r : Cut) (s x : Int) (d : Bool) (b : Nat) (L R : List Int)
    (nl : L.length=l.fine.size) :
    (node l s d r).tiles div b (L++x::R) =
      l.tiles div b L ++ [[x]] :: r.tiles div (b+l.fine.size+1) R := by simp [tiles,←nl]

theorem tiles_spec {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (n : xs.length=F.fine.size) :
    tierSizes (F.tiles div b xs)=F.tileWidths div b ∧ raw (F.tiles div b xs)=F.parts xs := by
  induction F generalizing b xs with
  | empty => exact ⟨rfl,rfl⟩
  | port l s d r =>
    have w := cut_spec (div b (l.size+1+r.size)) xs (by simpa [fine,Tree.size,pol.total] using n)
    have take : xs.take (l.size+1+r.size)=xs := by
      rw [List.take_of_length_le (by simpa [fine,Tree.size] using Nat.le_of_eq n)]
    simp [tiles,tileWidths,tierSizes,raw,parts,widths,cut,w.1,w.2,take]
  | node l s d r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions xs _ _ n
    rw [tiles_node _ _ _ _ _ _ _ _ _ nl,parts_node _ _ _ _ _ _ _ nl nr]
    obtain ⟨wl,al⟩ := ih b L nl
    obtain ⟨wr,ar⟩ := jh (b+l.fine.size+1) R nr
    simp only [tierSizes, raw] at *
    simp [tileWidths, wl,wr,al,ar,sizes]

theorem tiles_shapes {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat)
    (valid : b + F.fine.size ≤ N) :
    (F.tileWidths div b).flatten.sum=F.fine.size ∧
      Admissible gs b (F.tileWidths div b).flatten ∧ ∀c∈F.tileWidths div b,c≠[] := by
  induction F generalizing b with
  | empty => simp [tileWidths, fine, Tree.size, Admissible]
  | port l s d r =>
    have nc : div b (l.size+1+r.size)≠[] := by
      intro e; have t := pol.total b (l.size+1+r.size); rw [e] at t; simp at t; omega
    simpa [fine, Tree.size, tileWidths, nc, pol.total] using pol.localParts b _ valid
  | node l s d r ih jh =>
    have fin : b+(l.fine.size+1+r.fine.size)≤N := valid
    obtain ⟨wl,al,nl⟩ := ih b (by omega)
    obtain ⟨wr,ar,nr⟩ := jh (b+l.fine.size+1) (by omega)
    have only : Admissible gs (b+l.fine.size) [1] := ⟨by decide,pol.point _ (by omega),trivial⟩
    have joined := al.append (q:=1::(r.tileWidths div (b+l.fine.size+1)).flatten)
      (by rw [wl]; exact ⟨by decide,only.2.1,ar⟩)
    refine ⟨?_,?_,?_⟩
    · simp [tileWidths,fine,Tree.size,wl,wr]
      omega
    · simpa [tileWidths] using joined
    · intro c m
      rcases List.mem_append.mp m with m|m
      · exact nl _ m
      · rcases List.mem_cons.mp m with rfl|m
        · decide
        · exact nr _ m

theorem tiles_positive {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N) : TierPositive (F.tiles div b xs) := by
  intro c mc x mx e
  have w : x.length∈(tierSizes (F.tiles div b xs)).flatten :=
    List.mem_flatten.mpr ⟨sizes c,List.mem_map_of_mem mc,List.mem_map_of_mem mx⟩
  rw [(tiles_spec pol F b xs n).1] at w
  have p := (tiles_shapes pol F b valid).2.1.pos _ w
  simp [e] at p

private theorem raw_sizes (d : Tiers) : sizes (raw d)=(tierSizes d).map List.sum := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    simp [raw,tierSizes,sizes,List.length_flatten] at ih ⊢

private theorem recover_groups (cs ds : Blocks) (w : sizes cs=sizes ds) (v : cs.flatten=ds.flatten) :
    cs=ds := by rw [← cut_unpack cs, w, v, cut_unpack ds]

private theorem recover_tiers (d e : Tiers) (w : tierSizes d=tierSizes e) (v : raw d=raw e) : d=e := by
  induction d generalizing e with
  | nil => cases e <;> simp_all [tierSizes]
  | cons c d ih =>
    cases e with
    | nil => simp [tierSizes] at w
    | cons z e =>
      simp only [tierSizes,List.map_cons,List.cons.injEq] at w
      simp only [raw,List.map_cons,List.cons.injEq] at v
      rw [recover_groups c z w.1 v.1,ih e w.2 v.2]

theorem tiles_after_up {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (s x : Int) (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N) :
    F.tiles div b (scanFrom s x xs)=tierUp s x (F.tiles div b xs) := by
  apply recover_tiers
  · rw [tierSizes_up,(tiles_spec pol F b xs n).1,(tiles_spec pol F b _ (by simpa using n)).1]
  · rw [tierUp_raw _ _ _ (tiles_positive pol F b xs n valid),(tiles_spec pol F b xs n).2,
      (tiles_spec pol F b _ (by simpa using n)).2, parts_after_up F s x xs n]

theorem tiles_after_down {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (s x : Int) (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N) :
    F.tiles div b (scanBack s x xs)=tierDown s x (F.tiles div b xs) := by
  apply recover_tiers
  · rw [tierSizes_down,(tiles_spec pol F b xs n).1,(tiles_spec pol F b _ (by simpa [scanBack] using n)).1]
  · rw [tierDown_raw _ _ _ (tiles_positive pol F b xs n valid),(tiles_spec pol F b xs n).2,
      (tiles_spec pol F b _ (by simpa [scanBack] using n)).2,parts_after_down F s x xs n]

theorem tiled_raw {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (n : xs.length=F.fine.size) : (raw (F.tiles div b xs)).flatten=xs := by
  rw [(tiles_spec pol F b xs n).2,(parts_spec n).2]

theorem tiles_nonnil {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N) : ∀c∈F.tiles div b xs,c≠[] := by
  intro c m e
  have h : sizes c∈tierSizes (F.tiles div b xs) := List.mem_map_of_mem m
  rw [(tiles_spec pol F b xs n).1] at h
  exact (tiles_shapes pol F b valid).2.2 _ h (by simp [e,sizes])

theorem tiled_contacts {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (s : Int) (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N) (ub : ∀ v ∈ xs,v≤s) :
    contacts gs (marks s b xs) ≤ (DequeSplit.coarse (F.tiles div b xs)).flatten.count s := by
  let d := F.tiles div b xs
  have a : Admissible gs b (sizes d.flatten) := by
    rw [sizes_flat_tiers,(tiles_spec pol F b xs n).1]
    exact (tiles_shapes pol F b valid).2.1
  have eq : d.flatten.flatten=xs := by rw [←raw_flat_tiers]; exact tiled_raw pol F b xs n
  simpa only [eq, coarse_flat_tiers] using homogeneous_charge gs s b d.flatten a (eq ▸ ub)

theorem tiled_up_fee {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (s x : Int) (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N) (fresh : ∀v∈xs,v<s) :
    let G := fun ys => DequeSplit.coarse (F.tiles div b ys)
    contacts gs (marks s b (scanFrom s x xs)) + bank (G (scanFrom s x xs)) ≤
      bank (G xs)+2*(scanFrom s x (tops (F.parts xs))).count s := by
  let d := F.tiles div b xs
  have tp := tiles_positive pol F b xs n valid
  have np := nonempty_coarse (tiles_nonnil pol F b xs n valid)
  have old : ∀v∈(raw d).flatten,v<s := by rwa [tiled_raw pol F b xs n]
  have ff := DequeSplit.coarse_fresh d tp old
  have h := up_fee s x (DequeSplit.coarse d) np ff
  rw [← flatten_up s x (DequeSplit.coarse d) np, tops_coarse d tp,(tiles_spec pol F b xs n).2] at h
  have head := tiled_contacts pol F b (scanFrom s x xs) s (by simpa using n) valid (scan_upper fresh)
  have eq := tierUp_coarse s x d tp old
  dsimp only
  rw [tiles_after_up pol F b xs s x n valid,eq] at head ⊢
  exact Nat.le_trans (Nat.add_le_add_right head _) h

theorem tiled_down_fee {gs N div} (pol : Policy gs N div) (F : Cut) (b : Nat) (xs : List Int)
    (s x : Int) (n : xs.length=F.fine.size) (valid : b+F.fine.size≤N) (fresh : ∀v∈xs,v<s) :
    let G := fun ys => DequeSplit.coarse (F.tiles div b ys)
    contacts gs (marks s b (scanBack s x xs)) + bank (G (scanBack s x xs)) ≤
      bank (G xs)+2*(scanBack s x (tops (F.parts xs))).count s := by
  let d := F.tiles div b xs
  have tp := tiles_positive pol F b xs n valid
  have np := nonempty_coarse (tiles_nonnil pol F b xs n valid)
  have old : ∀v∈(raw d).flatten,v<s := by rwa [tiled_raw pol F b xs n]
  have ff := DequeSplit.coarse_fresh d tp old
  have h := down_fee s x (DequeSplit.coarse d) np ff
  have eqf : (down s x (DequeSplit.coarse d)).flatten = scanBack s x (DequeSplit.coarse d).flatten :=
    flatten_down _ _ _ np
  rw [←eqf,tops_coarse d tp,(tiles_spec pol F b xs n).2] at h
  have head := tiled_contacts pol F b (scanBack s x xs) s (by simpa [scanBack] using n) valid (scanBack_upper fresh)
  have eq := tierDown_coarse s x d tp old
  dsimp only
  rw [tiles_after_down pol F b xs s x n valid,eq] at head ⊢
  exact Nat.le_trans (Nat.add_le_add_right head _) (by simpa only [scanBack,List.count_reverse] using h)

end DequeSplit.Fringe.Cut
