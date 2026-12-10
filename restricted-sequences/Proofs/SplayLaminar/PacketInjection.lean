import SplayLaminar.PacketLedger

/-! A finite collection of first participant names is sent to one true
    pressure row of one shrinking packet. The number per site is explicit. -/
namespace SplayLaminar.Packet
open SplayTraversal.Fringe Finset
noncomputable section

theorem assigned {X A : Type*} [DecidableEq X] [DecidableEq A] (names : Finset X) (packets : Finset A)
    (K width : Nat) {n : Nat} (pop : A → Fin (n+1) → Nat) (billed : A → Fin n → Bool)
    (a b : Fin (n+1)) (ab : a≤b) (q : Fin n → Nat)
    (down : ∀p∈packets,∀i∈during a b,pop p i.succ≤pop p i.castSucc)
    (lose : ∀p∈packets,∀i∈during a b,billed p i=true → pop p i.succ<pop p i.castSucc)
    (disjointVisits : ∀i∈during a b,(∑p∈packets,if billed p i then pop p i.castSucc else 0) ≤ q i)
    (packet : X → A) (date : X → Fin n)
    (assigned : ∀x∈names,packet x∈packets ∧ date x∈during a b ∧ billed (packet x) (date x)=true)
    (fiber : ∀p∈packets,∀i∈during a b,
      (names.filter (fun x=>packet x=p ∧ date x=i)).card≤width) :
    K*names.card ≤ width*(K^2*packets.card + ∑i∈during a b,q i) := by
  classical
  have count:=many packets K pop billed a b ab down lose q disjointVisits
  let forP:=fun p=>names.filter (fun x=>packet x=p)
  have packetsFor : names.card=∑p∈packets,(forP p).card :=
    card_eq_sum_card_fiberwise (fun x xm=>(assigned x xm).1)
  have per (p) (pm:p∈packets) : (forP p).card≤width*((during a b).filter (fun i=>billed p i)).card := by
    let used:=(during a b).filter (fun i=>billed p i)
    have good (x) (xm:x∈forP p) : date x∈used := by
      obtain ⟨im,eq⟩:=mem_filter.mp xm
      obtain ⟨_,dt,pay⟩:=assigned x im
      exact mem_filter.mpr ⟨dt,eq ▸ pay⟩
    have dates:(forP p).card=∑i∈used,((forP p).filter (fun x=>date x=i)).card :=
      card_eq_sum_card_fiberwise good
    rw [dates]
    calc
      _ ≤ ∑_∈used,width := by
        apply sum_le_sum
        intro i im
        have cap:=fiber p pm i (mem_filter.mp im).1
        exact (card_le_card (fun x h=>by
          obtain ⟨h0,h1⟩:=mem_filter.mp h
          obtain ⟨h2,h3⟩:=mem_filter.mp h0
          exact mem_filter.mpr ⟨h2,h3,h1⟩)).trans cap
      _ = _ := by simp [Nat.mul_comm,used]
  have tot:=sum_le_sum per
  rw [←packetsFor,←Finset.mul_sum] at tot
  calc
    _ ≤ K*(width*(∑p∈packets,((during a b).filter fun i=>billed p i).card)) :=
      Nat.mul_le_mul_left _ tot
    _ = width*(K*∑p∈packets,((during a b).filter fun i=>billed p i).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ count

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.assigned
