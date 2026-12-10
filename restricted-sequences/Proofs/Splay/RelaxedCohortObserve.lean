import Splay.RelaxedCohortAge
import Splay.CohortObservedBill
/-! A literal pair in a tracked cohort on an actual pop gives a genuine
resident observation, including when the left member is the dying source. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open DequeSplay.Cohort (list_adj_parts consecutive_of_spine)
open Forest CohortBudget

theorem released_receipt {H : Trace κ} {p z : Nat} (valid : p<H.n) (mem : z∈names H p p) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=z := by
  obtain ⟨⟨u,y⟩,inside,eq⟩:=List.mem_map.mp mem
  dsimp at eq; subst y
  obtain ⟨time,cap,clean⟩:=(acquisition_mem H).mp inside
  obtain ⟨e,owner,target,_⟩:=H.clean_receipt (time.trans valid) cap clean
  exact ⟨e,owner,target⟩

theorem Follow.resident_receipt {H : Trace κ} {p t z : Nat}
    (F : Follow H (p+1) (names H p p)) (start : p<t) (valid : t≤H.n)
    (mem : z∈F.members t) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=z ∧ e.residentAt t := by
  have seed := (F.shrinks (Nat.le_refl (p+1)) (show p+1≤t by omega) valid).subset mem
  rw [F.initial] at seed
  obtain ⟨e,ed,ez⟩:=released_receipt (by omega) seed
  refine ⟨e,ed,ez,?_⟩
  unfold Trace.Receipt.residentAt
  rw [ed]
  refine ⟨start,valid,?_⟩
  intro v lower upper
  rw [ez]
  exact F.resident (u:=p+1) (Nat.le_refl _) (by omega) valid mem v (by omega) upper

/-- Concrete data required for one row of the future accounting list. -/
structure ActiveRow (H : Trace κ) where
  donor : Nat
  date : Nat
  members : List Nat
  valid : date<H.n
  pop : H.op date=.pop date
  path : ∃pre post, (H.atTime date).roots=pre++members++post
  received : ∀z∈members, ∃e:H.Receipt,e.donor=donor ∧ e.target=z ∧ e.residentAt date

namespace ActiveRow
variable {H : Trace κ}

def ofFollow {p t} (F : Follow H (p+1) (names H p p)) (start : p<t) (valid : t<H.n)
    (pop : H.op t=.pop t) (pre post : List Nat) (path : (H.atTime t).roots=pre++F.members t++post) :
    ActiveRow H := ⟨p,t,F.members t,valid,pop,⟨pre,post,path⟩,fun _ m=>F.resident_receipt start valid.le m⟩

theorem observation (a : ActiveRow H) {c z : Nat} (hit : (c,z)∈adj a.members) :
    ∃o:H.ResidentObservation,o.left.donor=a.donor ∧ o.left.target=c ∧ o.right.target=z ∧ o.row=a.date := by
  obtain ⟨pre,tail,part⟩:=list_adj_parts hit
  obtain ⟨l,ld,lc,lp⟩:=a.received c (by simp [part])
  obtain ⟨r,rd,rz,rp⟩:=a.received z (by simp [part])
  obtain ⟨u,v,path⟩:=a.path
  have adj : (H.atTime a.date).Consecutive c z := by
    apply consecutive_of_spine (pre:=u++pre) (post:=tail++v)
    simp [path,part,List.append_assoc]
  exact ⟨⟨l,r,ld.trans rd.symm,a.date,lp,rp,a.pop,by simpa only [lc,rz] using adj⟩,ld,lc,rz,rfl⟩

end ActiveRow
end DequeSplay.Relaxed.Cohort
