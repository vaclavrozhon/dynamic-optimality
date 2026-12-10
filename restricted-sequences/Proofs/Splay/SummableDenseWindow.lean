import Splay.SummableExceptions

/-! An active date is selected by its actual fraction of disappearing members.
The old population is charged to disjoint losses when many names disappear,
and to the visible resident volume when few disappear. -/
namespace DequeSplay.Relaxed.Cohort.Follow
open Finset
noncomputable section
open Classical
variable {κ : Nat} {H : Trace κ} {s : Nat} {seed : List Nat} (F : Follow H s seed)

def loss (t : Nat) := (F.members t).length-(F.members (t+1)).length

def denseDates (d : Nat) := F.paidDates.filter (fun t=>(F.members t).length≤d*F.loss t)

def firstDense (d k : Nat) := (F.denseDates d).take k

@[simp] theorem mem_dense {d t : Nat} : t∈F.denseDates d ↔ t∈F.paidDates ∧ (F.members t).length≤d*F.loss t := by
  simp [denseDates]

theorem first_paid {d k t : Nat} (tm : t∈F.firstDense d k) : t∈F.paidDates :=
  (F.mem_dense.mp ((List.take_sublist ..).subset tm)).1

theorem total_loss (R : Finset Nat) (available : ∀t∈R,t∈F.paidDates) (v : Nat)
    (before : ∀t∈R,t<v) (sv : s≤v) (endV : v≤H.n) :
    (∑t∈R,F.loss t)+(F.members v).length≤ seed.length := by
  induction R using Finset.induction_on_max generalizing v with
  | empty =>
    simpa [F.initial] using (F.shrinks (u:=s) le_rfl sv endV).length_le
  | insert x R less ih =>
    have no : x∉R := fun m=>(less x m).false
    have act:=F.mem_dates.mp (F.paid_mem.mp (available x (mem_insert_self ..))).1
    have prior:=ih (fun t m=>available t (mem_insert_of_mem m)) x less act.2.1 act.1.le
    have last:=before x (mem_insert_self ..)
    have shrink:=(F.shrinks (u:=x+1) (by omega) last endV).length_le
    have cut:=act.2.2.2.2
    rw [sum_insert no]
    unfold loss at *
    omega

theorem late_size {d k t : Nat} (ht : t∈F.denseDates d) (notEarly : t∉F.firstDense d k) :
    k*(F.members t).length≤d*seed.length := by
  let L:=F.firstDense d k
  let late:=(F.denseDates d).drop k
  have join : L++late=F.denseDates d := List.take_append_drop ..
  have tm : t∈late := (List.mem_append.mp (join ▸ ht)).resolve_left notEarly
  have lt : ∀z∈L,z<t := fun z h=>(List.pairwise_append.mp
    (join ▸ (F.paid_dates_order.filter _))).2.2 z h t tm
  have len : L.length=k := by
    have : 0<late.length := List.length_pos_of_mem tm
    change 0<((F.denseDates d).drop k).length at this
    rw [List.length_drop] at this
    simp [L,firstDense,Nat.min_eq_left (show k≤(F.denseDates d).length by omega)]
  let S:=L.toFinset
  have card : S.card=k := (List.toFinset_card_of_nodup
    (((F.paid_dates_order.filter _).imp (fun a=>Nat.ne_of_lt a)).sublist (List.take_sublist ..))).trans len
  have cur:=F.mem_dates.mp (F.paid_mem.mp (F.mem_dense.mp ht).1).1
  have size (z : Nat) (zm : z∈S) : (F.members t).length≤d*F.loss z := by
    have lm:=List.mem_toFinset.mp zm
    have dense:=F.mem_dense.mp ((List.take_sublist ..).subset lm)
    have earlier:=F.mem_dates.mp (F.paid_mem.mp dense.1).1
    exact ((F.shrinks earlier.2.1 (lt z lm).le cur.1.le).length_le).trans dense.2
  have estimate:=Finset.sum_le_sum size
  have losses:=F.total_loss S (fun z m=>F.first_paid (List.mem_toFinset.mp m)) t
    (fun z m=>lt z (List.mem_toFinset.mp m)) cur.2.1 cur.1.le
  have scale:=Nat.mul_le_mul_left d (show (∑z∈S,F.loss z)≤ seed.length by omega)
  simpa only [Finset.sum_const,card,Nat.nsmul_eq_mul,Finset.mul_sum] using estimate.trans (by
    simpa only [Finset.mul_sum] using scale)

end
end DequeSplay.Relaxed.Cohort.Follow
