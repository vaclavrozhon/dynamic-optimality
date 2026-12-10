import SplayLaminar.SparseRetainedBudget
import SplayLaminar.SparseRetainedCut

/-! The same physical minimum and maximum arm prices on a larger dictionary.
All partners are true cross-component disjoint pairs. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (E:PartialExecution)

theorem mask_clip {R:Finset Nat} {c l h lo hi:Nat} (span:Retained.Span E R c l h)
    (low:l≤lo) (high:hi≤h) (a:Fin (E.dates+1)) {y:Nat}
    (inside:y∈(clip lo hi (splaySeq E.initial E.word a)).inorder) : y∈E.maskOrigin R c := by
  rw [clip_filter _ (seq_bst E.initialBST E.word _),seq_keys] at inside
  obtain ⟨old,range⟩:=List.mem_filter.1 inside
  have limits:lo≤y ∧ y≤hi:=by simpa [inRange] using range
  exact mem_filter.2 ⟨List.mem_toFinset.2 old,(span.2 y (mem_iff_mem_toKeyList.2 old)).1 ⟨low.trans limits.1,limits.2.trans high⟩⟩

theorem mask_min_price {R:Finset Nat} {c l h hi:Nat} (span:Retained.Span E R c l h)
    {lo:Fin (E.dates+1)→Nat} {a b:Fin (E.dates+1)} (P:Proper E.initial E.word lo hi a b)
    (low:l≤lo a) (high:hi≤h) (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin E.dates)) (AW:during a b⊆W)
    (marked:E.maskSingle R W f) (own:∀i∈during a b,lo i.castSucc≤E.word i→E.word i≤hi→i.val∈E.skeleton.rowsOf R)
    (into:∀i∈during a b,∀y∈rowHits E.initial E.word i (lo i.castSucc) hi,y∈E.maskNames R c i) (rates:Execution.ColorRates) :
    rates.den*(∑i∈during a b,(colors f (rowHits E.initial E.word i (lo i.castSucc) hi)).card)≤rates.factor*E.maskBudget R c f W rates := by
  have eligible:=fun (y:Nat) (member:y∈(clip (lo a) hi (splaySeq E.initial E.word a)).inorder)=>E.mask_clip span low high a member
  have raw:=rates.ordinary P (fun i im _ _ y ym=>E.mask_active (into i im y ym)) f mono
    (fun i im lx xh y ym=>marked i (AW im) (own i im lx xh) y (mem_filter.1 (eligible y ym)).1)
  have palette: (Packet.palette (clip (lo a) hi (splaySeq E.initial E.word a)) f).card≤((E.maskOrigin R c).image f).card:=by
    apply card_le_card
    intro z zm
    obtain ⟨y,ym,eq⟩:=List.mem_map.1 (List.mem_toFinset.1 zm)
    exact mem_image.2 ⟨y,eligible y ym,eq⟩
  obtain ⟨q,p,v⟩:=E.mask_inputs _ (fun _=>hi) _ W AW into
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right palette 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add q p) 1))) v))

theorem mask_max_price {R:Finset Nat} {c l h low:Nat} (span:Retained.Span E R c l h)
    {top:Fin (E.dates+1)→Nat} {a b:Fin (E.dates+1)} (ab:a≤b) (floor:l≤low) (floorCap:low≤h) (topCap:∀i,top i≤h)
    (valid:∀i∈during a b,low≤top i.castSucc)
    (quiet:∀i∈during a b,top i.castSucc<E.word i→ rowHits E.initial E.word i low (top i.castSucc)=[])
    (stable:∀i∈during a b,(E.word i<low∨top i.castSucc<E.word i)→top i.succ=top i.castSucc)
    (moves:∀i∈during a b,low≤E.word i→E.word i≤top i.castSucc→top i.succ=E.word i-1 ∧ 0<E.word i)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin E.dates)) (AW:during a b⊆W) (marked:E.maskSingle R W f)
    (own:∀i∈during a b,low≤E.word i→E.word i≤top i.castSucc→i.val∈E.skeleton.rowsOf R)
    (into:∀i∈during a b,∀y∈rowHits E.initial E.word i low (top i.castSucc),y∈E.maskNames R c i) (rates:Execution.ColorRates) :
    rates.den*(∑i∈during a b,(colors f (rowHits E.initial E.word i low (top i.castSucc))).card)≤rates.factor*E.maskBudget R c f W rates := by
  let N:=E.initial.toKeyList.sum+h
  have bound (y:Nat) (mem:y∈E.initial) : y≤N:=(List.single_le_sum (fun j _=>Nat.zero_le j) y (mem_iff_mem_toKeyList.1 mem)).trans (Nat.le_add_right ..)
  have hn:h≤N:=Nat.le_add_left ..
  have eligible:=fun (y:Nat) (member:y∈(clip low (top a) (splaySeq E.initial E.word a)).inorder)=>E.mask_clip span floor (topCap a) a member
  have raw:=Mirror.max_transfer E.initialBST E.present E.skeleton.word_injective bound low top (floorCap.trans hn) (fun i=>(topCap i).trans hn)
    a b ab valid (fun i im _ y ym=>E.mask_active (into i im y ym)) quiet stable moves
    (fun i im _ _ y ym=>E.mask_active (into i im y ym)) f mono
    (fun i im lx xh y ym=>marked i (AW im) (own i im lx xh) y (mem_filter.1 (eligible y ym)).1)
    rates.den rates.startup rates.fee rates.factor rates.ordinary
  have palette: (Packet.palette (clip low (top a) (splaySeq E.initial E.word a)) f).card≤((E.maskOrigin R c).image f).card:=by
    apply card_le_card
    intro z zm
    obtain ⟨y,ym,eq⟩:=List.mem_map.1 (List.mem_toFinset.1 zm)
    exact mem_image.2 ⟨y,eligible y ym,eq⟩
  obtain ⟨q,p,v⟩:=E.mask_inputs (fun _=>low) _ _ W AW into
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right palette 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add q p) 1))) v))


#print axioms mask_min_price
#print axioms mask_max_price
end
end SplayLaminar.Preorder.PartialExecution
