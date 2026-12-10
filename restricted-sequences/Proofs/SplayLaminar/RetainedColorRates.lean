import SplayLaminar.PacketMaxTransfer
import SplayLaminar.RetainedColorBudget

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (H:Execution)
/-- An arm price and its two endpoint conditions for a single precision. -/
structure ColorRates where
  den : Nat
  startup : Nat
  fee : Nat
  factor : Nat
  positive : 1≤den
  start : den ≤ startup
  ordinary : Mirror.MinPrice den startup fee factor
  virgin : ∀q p v g:Nat,den*(15*q+2*p)+4*v+4*den*g*(1+Nat.clog 2 den)
    ≤ 16*(startup*(g+1)+fee*(q+p+1)+v)

def ColorRates.combined (B:ColorRates) := 3*B.factor+17

def rateBudget (R:Finset Nat) (c:Nat) (f:Nat→Nat) (W:Finset (Fin H.dates)) (rates:ColorRates) :=
  rates.startup*(((H.originalAtom R c).image f).card+1)+rates.fee*((∑i∈W,H.rich R c i)+(∑i∈W,H.partnersAt R c i)+1)+
    ∑i∈W,(H.coarseNames R c i).card

theorem proper_fine_at_rate {R:Finset Nat} (closed:H.Closed R) {c l h hi:Nat} (span:H.AtomInterval (H.forkNames R) c l h)
    {lo:Fin (H.dates+1)→Nat} {a b:Fin (H.dates+1)} (P:Proper H.initial H.word lo hi a b)
    (low:l≤lo a) (high:hi≤h) (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W)
    (marked:H.singleOn R W f) (own:∀i∈during a b,lo i.castSucc≤H.word i→H.word i≤hi→i.val∈H.rowsOf R)
    (into:∀i∈during a b,∀y∈rowHits H.initial H.word i (lo i.castSucc) hi,y∈H.coarseNames R c i) (rates:ColorRates) :
    rates.den*(∑i∈during a b,(colors f (rowHits H.initial H.word i (lo i.castSucc) hi)).card)≤rates.factor*H.rateBudget R c f W rates := by
  have eligible:=fun (y:Nat) (member:y∈(clip (lo a) hi (splaySeq H.initial H.word a)).inorder)=>H.original_in_clip span low high a member
  have raw:=rates.ordinary P (fun i im _ _ y ym=>H.coarse_has closed (into i im y ym)) f mono
    (fun i im lx xh y ym=>marked i (AW im) (own i im lx xh) y (mem_filter.1 (eligible y ym)).1)
  have palette: (Packet.palette (clip (lo a) hi (splaySeq H.initial H.word a)) f).card≤((H.originalAtom R c).image f).card:=by
    apply card_le_card
    intro z zm
    obtain ⟨y,ym,eq⟩:=List.mem_map.1 (List.mem_toFinset.1 zm)
    exact mem_image.2 ⟨y,eligible y ym,eq⟩
  obtain ⟨q,p,v⟩:=H.colored_inputs _ (fun _=>hi) _ W AW into
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right palette 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add q p) 1))) v))

theorem max_fine_at_rate {R:Finset Nat} (closed:H.Closed R) {c l h low:Nat} (span:H.AtomInterval (H.forkNames R) c l h)
    {top:Fin (H.dates+1)→Nat} {a b:Fin (H.dates+1)} (ab:a≤b) (floor:l≤low) (floorCap:low≤h) (topCap:∀i,top i≤h)
    (valid:∀i∈during a b,low≤top i.castSucc)
    (quiet:∀i∈during a b,top i.castSucc<H.word i→ rowHits H.initial H.word i low (top i.castSucc)=[])
    (stable:∀i∈during a b,(H.word i<low∨top i.castSucc<H.word i)→top i.succ=top i.castSucc)
    (moves:∀i∈during a b,low≤H.word i→H.word i≤top i.castSucc→top i.succ=H.word i-1 ∧ 0<H.word i)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (own:∀i∈during a b,low≤H.word i→H.word i≤top i.castSucc→i.val∈H.rowsOf R)
    (into:∀i∈during a b,∀y∈rowHits H.initial H.word i low (top i.castSucc),y∈H.coarseNames R c i) (rates:ColorRates) :
    rates.den*(∑i∈during a b,(colors f (rowHits H.initial H.word i low (top i.castSucc))).card)≤rates.factor*H.rateBudget R c f W rates := by
  let N:=H.initial.toKeyList.sum+h
  have bound (y:Nat) (mem:y∈H.initial) : y≤N:=(List.single_le_sum (fun j _=>Nat.zero_le j) y (mem_iff_mem_toKeyList.1 mem)).trans (Nat.le_add_right ..)
  have hn:h≤N:=Nat.le_add_left ..
  have eligible:=fun (y:Nat) (member:y∈(clip low (top a) (splaySeq H.initial H.word a)).inorder)=>H.original_in_clip span floor (topCap a) a member
  have raw:=Mirror.max_transfer H.initialBST H.all_present H.word_injective bound low top (floorCap.trans hn) (fun i=>(topCap i).trans hn)
    a b ab valid (fun i im _ y ym=>H.coarse_has closed (into i im y ym)) quiet stable moves
    (fun i im _ _ y ym=>H.coarse_has closed (into i im y ym)) f mono
    (fun i im lx xh y ym=>marked i (AW im) (own i im lx xh) y (mem_filter.1 (eligible y ym)).1)
    rates.den rates.startup rates.fee rates.factor rates.ordinary
  have palette: (Packet.palette (clip low (top a) (splaySeq H.initial H.word a)) f).card≤((H.originalAtom R c).image f).card:=by
    apply card_le_card
    intro z zm
    obtain ⟨y,ym,eq⟩:=List.mem_map.1 (List.mem_toFinset.1 zm)
    exact mem_image.2 ⟨y,eligible y ym,eq⟩
  obtain ⟨q,p,v⟩:=H.colored_inputs (fun _=>low) _ _ W AW into
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right palette 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add q p) 1))) v))


end
end SplayLaminar.Preorder.Execution
