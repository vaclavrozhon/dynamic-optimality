import Splay.BufferedCalendar
import Splay.BufferColorCount
import Splay.ReceiptSites

/-! The finite color average applies directly to distinct donor/slab
coordinates in the true physical forest. -/
namespace DequeSplay.Relaxed.Trace.Buffered
open Forest DequeMatrix DequeHorizontal
variable {κ : Nat} {H : Trace κ}

theorem colored_sites {ι : Type*} (E : Finset ι) (mark : ι→H.Buffered)
    (black : Nat→Prop) (kept : ∀i∈E,(mark i).Kept black) (J : TimeSlabs)
    (A : Finset Nat) (c k K : Nat)
    (short : ∀i∈E,((mark i).visits J).card<k)
    (cap : ∀i∈E,(H.farTimes (mark i).target).length≤K)
    (donors : ∀i∈E,(mark i).donor∈A) (columns : ∀i∈E,J.index (mark i).date<c)
    (unique : ∀i∈E,∀j∈E,(mark i).donor=(mark j).donor →
      J.index (mark i).date=J.index (mark j).date→i=j) :
    E.card≤(k+1)*((5*chunkCoefficient)*((K+2)*max A.card c)+A.card) := by
  classical
  let ds := A.sort (·≤·)
  let rank := ds.idxOf
  let R := fun (i : Nat) => ds[i]?.getD 0
  have len : ds.length = A.card := by simp [ds]
  have rd (i j : Nat) (lt : i<j) (hj : j<A.card) : R i < R j := by
    have hi : i<ds.length := by omega
    have endj : j<ds.length := by omega
    have inc := (Finset.sortedLT_sort A) (a := ⟨i,hi⟩) (b := ⟨j,endj⟩) lt
    change ds[i] < ds[j] at inc
    simpa only [R,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem endj,Option.getD_some] using inc
  have rankFacts (s : Nat) (inside : s∈A) : rank s < A.card ∧ R (rank s)=s := by
    have m : s∈ds := by simpa [ds] using inside
    have lt := List.idxOf_lt_length_iff.mpr m
    exact ⟨by dsimp [rank]; omega, by simp [R,rank,List.getElem?_idxOf m]⟩
  apply Nat.le_trans _ (Colored.rectangle H black J k K A.card c R rd)
  rw [←ReceiptGrid.support_size]
  apply Finset.card_le_card_of_injOn (fun i=>(rank (mark i).donor,J.index (mark i).date))
  · intro i m
    have r:=rankFacts _ (donors i m)
    have hit : Colored.matrix H black J k K R (rank (mark i).donor) (J.index (mark i).date)=true :=
      Colored.matrix_hit.mpr ⟨⟨mark i,kept i m⟩,r.2.symm,rfl,short i m,cap i m⟩
    simp [ReceiptGrid.support,r.1,columns i m,hit]
  · intro i im j jm eq
    have rows:=congrArg (fun v:Nat×Nat=>R v.1) eq
    have cols:=congrArg (fun v:Nat×Nat=>v.2) eq
    exact unique i im j jm
      (by simpa only [(rankFacts _ (donors i im)).2,(rankFacts _ (donors j jm)).2] using rows) cols

theorem sites_budget {ι : Type} [DecidableEq ι] (E : Finset ι) (mark : ι→H.Buffered)
    (J : TimeSlabs) (A : Finset Nat) (c k K q : Nat)
    (gaps : ∀i∈E,(mark i).buffer.length≤q)
    (short : ∀i∈E,((mark i).visits J).card<k)
    (cap : ∀i∈E,(H.farTimes (mark i).target).length≤K)
    (donors : ∀i∈E,(mark i).donor∈A) (columns : ∀i∈E,J.index (mark i).date<c)
    (unique : ∀i∈E,∀j∈E,(mark i).donor=(mark j).donor →
      J.index (mark i).date=J.index (mark j).date→i=j) :
    E.card≤2*(2*q+3)^2*((k+1)*((5*chunkCoefficient)*((K+2)*max A.card c)+A.card)) := by
  classical
  let M:=E.sup (fun i=>(mark i).target)
  let enc (x:Nat):Fin (M+1):=⟨min x M,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩
  have enc_inj {x y : Nat} (xm : x≤M) (ym : y≤M) (eq : enc x=enc y) : x=y := by
    simpa only [enc,min_eq_left xm,min_eq_left ym] using congrArg Fin.val eq
  let P (i:ι):=enc (mark i).donor
  let Z (i:ι):=enc (mark i).target
  let W (i:ι):=(mark i).buffer.toFinset.image enc
  have maxZ {i} (m:i∈E) : (mark i).target≤M:=Finset.le_sup (f:=fun i=>(mark i).target) m
  have sep {i} (m:i∈E) : P i∉W i ∧ Z i∉W i := by
    constructor
    all_goals
      rintro bad
      obtain ⟨w,win,eq⟩:=Finset.mem_image.mp bad
      have bounds:=(mark i).buffer_between (List.mem_toFinset.mp win)
      have wx:=bounds.2.le.trans (maxZ m)
    · exact (Nat.ne_of_gt bounds.1) (enc_inj wx ((mark i).afterDonor.le.trans (maxZ m)) eq)
    · exact (Nat.ne_of_lt bounds.2) (enc_inj wx (maxZ m) eq)
  apply SplayBufferColor.average q E P Z W
  · intro i m h
    exact (Nat.ne_of_lt (mark i).afterDonor) (enc_inj ((mark i).afterDonor.le.trans (maxZ m)) (maxZ m) h)
  · intro i m;exact sep m
  · intro i m
    apply Finset.card_image_le.trans
    exact (List.toFinset_card_le _).trans (gaps i m)
  · intro color
    let E' := E.filter (fun i=>color∈SplayBufferColor.survival q (P i) (Z i) (W i))
    let black (v:Nat):Prop:=color (enc v)=0
    have inside {i} (m:i∈E') : i∈E:=(Finset.mem_filter.mp m).1
    apply colored_sites E' mark black _ J A c k K
      (fun _ m=>short _ (inside m)) (fun _ m=>cap _ (inside m))
      (fun _ m=>donors _ (inside m)) (fun _ m=>columns _ (inside m))
      (fun _ m _ n=>unique _ (inside m) _ (inside n))
    intro i m
    have live:=inside m
    obtain ⟨px,zx,white⟩:=(SplayBufferColor.survives_iff (sep live).1 (sep live).2).mp (Finset.mem_filter.mp m).2
    exact ⟨px,zx,fun w wm=>white (enc w) (Finset.mem_image.mpr ⟨w,List.mem_toFinset.mpr wm,rfl⟩)⟩

end DequeSplay.Relaxed.Trace.Buffered
