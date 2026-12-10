import Splay.CohortLagBlock
import Splay.CohortAges
import Splay.AllAgeBadCoverage

/-! Bound every older-name receipt bill on unrestricted physical
observations by the logarithmic number of rounds in its actual lag block. -/
namespace DequeSplay.Cohort
open Forest
noncomputable section
open Classical

theorem predecessor_unique {a : Forest} (ord : a.Ordered) {x y z : Nat}
    (one : a.Consecutive x z) (two : a.Consecutive y z) : x=y := by
  have ex {u v : Nat} (first : a.Consecutive u z) (second : a.Consecutive v z) (uv : u<v) : False := by
    obtain ⟨_,_,_,K,own,_,interval⟩ := first.interior ord
    obtain ⟨vr,_,vz,_⟩ := second.interior ord
    exact root_not_below ord own (interval v (root_mem vr) uv vz) vr
  exact Nat.le_antisymm (Nat.le_of_not_gt (ex two one)) (Nat.le_of_not_gt (ex one two))

theorem two_mem_length {xs : List Nat} {u v : Nat} (a : u∈xs) (b : v∈xs) (different : u<v) :
    2≤xs.length := by
  cases xs with
  | nil => simp at a
  | cons x xs =>
    cases xs with
    | nil => simp at a b; omega
    | cons y ys => simp

abbrev lagTrack {H : Trace} (e : H.Receipt) := follow H (e.donor+1) (lagNames e) (lag_place e)

theorem older_row {H : Trace} (o : H.ResidentObservation)
    (old : o.right.date<o.left.acquire) : o.row∈(lagTrack o.right).dates := by
  let F := lagTrack o.right
  have r := o.adjacent.interior (H.ordered _ o.leftLive.2.1)
  have z : o.right.target∈F.members o.row := F.of_resident o.right
    (lagContains _ _ rfl o.right.tagOnCapture.1 (by omega)) o.rightLive
    (H.live_before_death o.rightLive.2.1 (root_mem r.2.1))
  have initial := lagContains o.right o.left o.sameDonor old (Nat.le_of_lt o.captures_ordered)
  have c : o.left.target∈F.members o.row := by
    apply F.kept_of_clean (u:=o.right.donor+1) (by omega) (by have := o.rightLive.1; omega)
      o.rightLive.2.1 (H.live_before_death o.leftLive.2.1 (root_mem r.1))
    · simpa [F.initial] using initial
    · intro u lo hi; exact o.leftLive.2.2 u (by have := o.sameDonor; omega) hi
  exact F.mem_dates.mpr ⟨o.row_lt_bound,by have := o.rightLive.1; omega,
    two_mem_length c z o.ordered,o.pop,o.left.target,c,r.1⟩

end
end DequeSplay.Cohort

namespace DequeSplay.Trace.DropSite
open Cohort
noncomputable section
open Classical

theorem old_names_log {H : DequeSplay.Trace} (Z : Finset (DropSite H)) (e : H.Receipt) :
    (oldNames Z e).card ≤ 2*(1+Nat.log2 (1+e.trueLag)) := by
  let U := Z.filter (fun s=>s.obs.right=e ∧ e.date<s.obs.left.acquire)
  let D := U.image (fun s=>s.obs.row)
  have chooseSite (x : Nat) (h : x∈oldNames Z e) : ∃v∈U,v.obs.left.target=x :=
    Finset.mem_image.mp h
  choose site inU siteName using chooseSite
  let when (x : Nat) := if h : x∈oldNames Z e then (site x h).obs.row else 0
  have counted : (oldNames Z e).card≤D.card := by
    apply Finset.card_le_card_of_injOn (f:=when)
    · intro x hx
      change x∈oldNames Z e at hx
      simpa [when,hx,D] using Finset.mem_image_of_mem (fun s=>s.obs.row) (inU x hx)
    · intro x hx y hy same
      change x∈oldNames Z e at hx
      change y∈oldNames Z e at hy
      simp [when,hx,hy] at same
      let a := (site x hx).obs
      let b := (site y hy).obs
      have ra : a.right=e := (Finset.mem_filter.mp (inU x hx)).2.1
      have rb : b.right=e := (Finset.mem_filter.mp (inU y hy)).2.1
      have ba : (H.atTime a.row).Consecutive b.left.target a.right.target := by
        rw [show a.row=b.row from same,ra,←rb]; exact b.adjacent
      exact (siteName x hx).symm.trans ((predecessor_unique (H.ordered _ a.leftLive.2.1) a.adjacent ba).trans (siteName y hy))
  have qual (t : Nat) (tD : t∈D) : t∈(lagTrack e).dates := by
    obtain ⟨v,vm,rfl⟩ := Finset.mem_image.mp tD
    obtain ⟨_,right,low⟩ := Finset.mem_filter.mp vm
    subst e; exact older_row _ low
  have bound := (lagTrack e).count_dates D qual
  have size := lag_size e
  have doubled : 1+(lagNames e).length ≤ 2*(1+e.trueLag) := by omega
  have lb : (1+(lagNames e).length).log2 ≤ (2*(1+e.trueLag)).log2 :=
    (Nat.le_log2 (by omega)).mpr (((Nat.le_log2 (by omega : 1+(lagNames e).length≠0)).mp (Nat.le_refl _)).trans doubled)
  rw [Nat.log2_two_mul (by omega)] at lb
  omega

end
end DequeSplay.Trace.DropSite
