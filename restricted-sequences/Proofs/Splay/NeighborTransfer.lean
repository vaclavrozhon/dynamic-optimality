import Splay.NeighborDurable
import Splay.ReceiptSlabs

/-! The first literal adjacency of a pair supplies one canonical initial
tag. Across distinct target names of a physical donor, its tag intervals
up to the durable acquisition are disjoint and ordered. Thus one final
calendar slab can be billed by at most two initial slab columns. -/
namespace DequeSplay
open Forest
namespace Trace

theorem Receipt.same_acquire {H : Trace} (a b : H.Receipt) (sameD : a.donor=b.donor)
    (sameY : a.target=b.target) : a.acquire=b.acquire := by
  have never {x y : H.Receipt} (p : x.donor=y.donor) (z : x.target=y.target) : ¬x.acquire<y.acquire := by
    intro lt
    have xv:=x.valid
    have yv:=y.valid
    have xb:=x.before
    have yb:=y.before
    have yp : H.Capture y.acquire x.donor x.target:=by simpa only [p,z] using y.pair
    obtain ⟨u,lo,hi,far⟩:=H.far_before_recapture (by omega) (by omega) x.pair yp lt (by omega)
    have old:=x.tagOnCapture.1
    exact x.tagOnRelease.2.2 u (by omega) (by omega) (.inr far)
  have :=never sameD sameY
  have :=never sameD.symm sameY.symm
  omega

theorem Receipt.same_date {H : Trace} (a b : H.Receipt) (sameD : a.donor=b.donor)
    (sameY : a.target=b.target) : a.date=b.date := by
  have q:=a.same_acquire b sameD sameY
  exact H.tag_unique a.tagOnCapture (by simpa only [q,sameY] using b.tagOnCapture)

structure NeighborOrigin (H : Trace) where
  donor : Nat
  target : Nat
  seen : Nat
  date : Nat
  valid : seen≤H.n
  path : (H.atTime seen).Consecutive donor target
  earliest : ∀u,u<seen→¬(H.atTime u).Consecutive donor target
  tag : H.Tag seen target date

theorem neighbor_origin (H : Trace) {c z v : Nat} (hi : v≤H.n)
    (path : (H.atTime v).Consecutive c z) :
    ∃a : H.NeighborOrigin,a.donor=c ∧ a.target=z ∧ a.seen≤v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases old : ∃u,u<v ∧ (H.atTime u).Consecutive c z
    · obtain ⟨u,uv,event⟩:=old
      obtain ⟨a,d,y,s⟩:=ih u uv (by omega) event
      exact ⟨a,d,y,by omega⟩
    · have present:=(path.interior (H.ordered _ hi)).2.1
      obtain ⟨f,tag⟩:=H.tag_exists hi (root_mem present)
      exact ⟨⟨c,z,v,f,hi,path,fun u uv e=>old ⟨u,uv,e⟩,tag⟩,rfl,rfl,Nat.le_refl _⟩

namespace NeighborOrigin
variable {H : Trace}

theorem firstTag (a b : H.NeighborOrigin) (d : a.donor=b.donor) (y : a.target=b.target) :
    a.date=b.date := by
  have vp : (H.atTime b.seen).Consecutive a.donor a.target:=by simpa only [d,y] using b.path
  have both : a.seen=b.seen := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt=>a.earliest _ lt vp)
    · exact Nat.le_of_not_gt (fun lt=>b.earliest _ lt (by simpa only [←d,←y] using a.path))
  exact H.tag_unique a.tag (by simpa only [both,y] using b.tag)

theorem chronological (a b : H.NeighborOrigin) (d : a.donor=b.donor) (y : a.target<b.target) : a.seen<b.seen := by
  apply Nat.lt_of_not_ge
  intro reverse
  have m:=H.consecutive_successor_mono (by simpa only [←d] using b.path :
    (H.atTime b.seen).Consecutive a.donor b.target) a.path reverse a.valid
  omega

/-- An actual observation on the same donor with the original tag either
is a last distinct neighbor or has this canonical durable receipt. -/
theorem next_durable (a b : H.NeighborOrigin) (d : a.donor=b.donor) (y : a.target<b.target) :
    ∃e : H.Receipt,e.donor=a.donor ∧ e.target=a.target ∧
      a.seen≤e.acquire ∧ e.acquire<b.seen ∧ a.date≤e.date ∧ e.date<b.date ∧
      ∀r : H.Receipt,r.donor=a.donor→a.seen≤r.acquire→r.acquire<e.acquire→False := by
  have before:=a.chronological b d y
  exact H.next_neighbor_receipt a.path (by simpa only [d] using b.path) (Nat.le_of_lt before) b.valid y a.tag b.tag
end NeighborOrigin

structure NeighborTransfer (H : Trace) where
  first : H.NeighborOrigin
  final : H.Receipt
  donor : final.donor=first.donor
  target : final.target=first.target
  acquired : first.seen≤final.acquire

namespace NeighborTransfer
variable {H : Trace}

theorem lower (a : H.NeighborTransfer) : a.first.date≤a.final.date := by
  have old:=a.first.tag
  have later : H.Tag a.final.acquire a.first.target a.final.date:=a.target ▸ a.final.tagOnCapture
  exact Nat.le_of_not_gt (fun lt=>later.2.2 _ lt (Nat.lt_of_lt_of_le old.1 a.acquired) old.2.1)

theorem ordered_intervals (a b : H.NeighborTransfer) (d : a.first.donor=b.first.donor)
    (y : a.first.target<b.first.target) : a.final.date<b.first.date := by
  obtain ⟨e,ed,ey,_,_,_,upper,_⟩:=a.first.next_durable b.first d y
  have same:=a.final.same_date e (a.donor.trans ed.symm) (a.target.trans ey.symm)
  omega

/-- Two transfers to this donor whose final date falls in the same slab J
cannot both start strictly before J unless their initial slab is identical. -/
theorem previous_slab_unique (J : TimeSlabs) (a b : H.NeighborTransfer)
    (d : a.first.donor=b.first.donor) (ends : J.index a.final.date=J.index b.final.date)
    (earlyA : J.index a.first.date<J.index a.final.date)
    (earlyB : J.index b.first.date<J.index b.final.date) : J.index a.first.date=J.index b.first.date := by
  rcases Nat.lt_trichotomy a.first.target b.first.target with left|eq|right
  · have sort:=a.ordered_intervals b d left
    have inversion:=J.time_lt (show J.index b.first.date<J.index a.final.date by omega)
    omega
  · rw [a.first.firstTag b.first d eq]
  · have sort:=b.ordered_intervals a d.symm right
    have inversion:=J.time_lt (show J.index a.first.date<J.index b.final.date by omega)
    omega

/-- If the original slab ends at or after the first observation, then the
durable transfer has zero lag beyond the end of its final slab. -/
theorem final_zero_lag (J : TimeSlabs) (a b : H.NeighborOrigin) (d : a.donor=b.donor)
    (y : a.target<b.target) (openEnd : a.seen≤J.upper (J.index a.date)) :
    ∃e : H.Receipt,e.donor=a.donor ∧ e.target=a.target ∧
      a.date≤e.date ∧ e.date<b.date ∧
      ∀r : H.Receipt,r.donor=a.donor→J.upper (J.index e.date)<r.acquire→r.acquire<e.acquire→False := by
  obtain ⟨e,ed,ey,_,_,low,high,no⟩:=a.next_durable b d y
  have slab : J.index a.date≤J.index e.date:=Nat.le_of_not_gt (fun neg=>Nat.not_lt_of_ge low (J.time_lt neg))
  have endAt : J.upper (J.index a.date)≤J.upper (J.index e.date) := by
    rcases Nat.lt_or_eq_of_le slab with lt|eq
    · exact Nat.le_trans (J.separates lt) (J.contains _)
    · simp [eq]
  exact ⟨e,ed,ey,low,high,fun r same lb rb=>no r same (by omega) rb⟩

theorem last_column_bound (J : TimeSlabs) (c b : Nat) (cols : List Nat) (distinct : cols.Nodup)
    (orig : ∀i∈cols,∃a : H.NeighborTransfer,a.first.donor=c ∧ J.index a.final.date=b ∧ J.index a.first.date=i) :
    cols.length≤2 := by
  have below (i : Nat) (m : i∈cols) : i≤b := by
    obtain ⟨a,_,ends,start⟩:=orig i m
    exact Nat.le_of_not_gt (fun gt=>Nat.not_lt_of_ge a.lower (J.time_lt (by omega)))
  have same (i j : Nat) (mi : i∈cols) (mj : j∈cols) (ib : i<b) (jb : j<b) : i=j := by
    obtain ⟨a,ad,ae,af⟩:=orig i mi
    obtain ⟨z,zd,ze,zf⟩:=orig j mj
    have result:=previous_slab_unique J a z (ad.trans zd.symm) (ae.trans ze.symm) (by omega) (by omega)
    omega
  cases cols with
  | nil => decide
  | cons i rest =>
    cases rest with
    | nil => simp
    | cons j rest =>
      cases rest with
      | nil => simp
      | cons k tail =>
        have mi : i∈i::j::k::tail:=by simp
        have mj : j∈i::j::k::tail:=by simp
        have mk : k∈i::j::k::tail:=by simp
        have di:=below i mi; have dj:=below j mj;have dk:=below k mk
        have ij : i≠j:=fun eq=>(List.nodup_cons.mp distinct).1 (by simp [eq])
        have jk : j≠k:=fun eq=>(List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [eq])
        have ik : i≠k:=fun eq=>(List.nodup_cons.mp distinct).1 (by simp [eq])
        by_cases ib : i=b
        · exact (jk (same j k mj mk (by omega) (by omega))).elim
        · by_cases jb : j=b
          · exact (ik (same i k mi mk (by omega) (by omega))).elim
          · exact (ij (same i j mi mj (by omega) (by omega))).elim

end NeighborTransfer

namespace NeighborOrigin
variable {H : Trace}

def Last (a : H.NeighborOrigin) := ∀b : H.NeighborOrigin,b.donor=a.donor→b.target≤a.target

theorem last_unique_tag (a b : H.NeighborOrigin) (al : a.Last) (bl : b.Last) (same : a.donor=b.donor) :
    a.target=b.target ∧ a.date=b.date := by
  have eq:=Nat.le_antisymm (bl a same) (al b same.symm)
  exact ⟨eq,a.firstTag b same eq⟩

theorem last_or_transfer (a : H.NeighborOrigin) :
    a.Last ∨ ∃e : H.NeighborTransfer,e.first=a ∧
      ∀r : H.Receipt,r.donor=a.donor→a.seen≤r.acquire→r.acquire<e.final.acquire→False := by
  by_cases larger : ∃b : H.NeighborOrigin,b.donor=a.donor ∧ a.target<b.target
  · obtain ⟨b,d,y⟩:=larger
    obtain ⟨e,ed,ey,lower,_,_,_,alone⟩:=a.next_durable b d.symm y
    exact .inr ⟨⟨a,e,ed,ey,lower⟩,rfl,alone⟩
  · exact .inl (fun b d=>Nat.le_of_not_gt (fun y=>larger ⟨b,d,y⟩))

/-- A different current tag supplies exactly the paid previously-seen
calendar event; an unchanged tag uses the canonical origin. -/
theorem classify (a : H.NeighborOrigin) {t g : Nat}
    (seen : (H.atTime t).Consecutive a.donor a.target) (valid : t≤H.n) (tag : H.Tag t a.target g) :
    g=a.date ∨ ∃e : H.NeighborMark,e.donor=a.donor ∧ e.target=a.target ∧ e.date=g := by
  have early : a.seen≤t:=Nat.le_of_not_gt (fun bad=>a.earliest _ bad seen)
  have f0:=a.tag.1
  have atG:=tag.1
  by_cases identical : g=a.date
  · exact .inl identical
  have increasing : a.date<g := by
    apply Nat.lt_of_le_of_ne _ (Ne.symm identical)
    exact Nat.le_of_not_gt (fun reverse=>tag.2.2 _ reverse (by omega) a.tag.2.1)
  have post : a.seen≤g:=Nat.le_of_not_gt (fun before=>a.tag.2.2 _ increasing before tag.2.1)
  obtain ⟨c,z,cz,_⟩:=seen.interior (H.ordered _ valid)
  have live:=H.live_before_death valid (root_mem c)
  obtain ⟨f,other⟩:=H.tag_exists valid (root_mem c)
  have far:=(H.increasing_tags valid cz c z other tag).2
  exact .inr ⟨⟨a.donor,a.target,g,a.seen,post,by omega,by omega,a.path,far⟩,rfl,rfl,rfl⟩
end NeighborOrigin
end Trace
end DequeSplay
