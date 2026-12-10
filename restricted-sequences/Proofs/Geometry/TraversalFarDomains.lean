import Geometry.TraversalCalendarOscillator

/-! Signatures of opposite-source columns on an arbitrary sample of
source ranks. Equal nonempty signatures form a consecutive group even
if arbitrary other, unused far columns have been deleted. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

theorem reach_old {f t x y : Nat} (old : f≤t) (h : A.Reach t x y) : A.Reach f x y :=
  fun z lo hi=>A.live_mono (h z lo hi) old

theorem reach_symmetric {t x y : Nat} (h : A.Reach t x y) : A.Reach t y x :=
  fun z lo hi=>h z (by omega) (by omega)

theorem reach_joined {t x y z : Nat} (l : A.Reach t x y) (r : A.Reach t y z) :
    A.Reach t x z := by
  intro v lo hi
  by_cases inL : min x y≤v ∧ v≤max x y
  · exact l v inL.1 inL.2
  · exact r v (by omega) (by omega)

theorem reach_inside {t p x y : Nat} (h : A.Reach t p y) (lo : min p y≤x) (hi : x≤max p y) :
    A.Reach t p x := fun z l r => h z (by omega) (by omega)

/-- The daughter on the near side of an opposite source, including every
rank in that child component. -/
def FarDomain (d : Bool) (f x : Nat) : Prop :=
  rayRank d x<rayRank d (A.src f) ∧ A.Reach f (A.src f) x

theorem own_far_domain {d : Bool} {t y f : Nat} (m : A.RunMark d t y f) :
    A.FarDomain d f (A.src t) := by
  have lo:=m.1.2
  have far:=m.2.2.1.2
  have back : rayRank d y<rayRank d (A.src f) := by cases d <;> simp [rayRank] at far ⊢ <;> omega
  exact ⟨by omega,A.reach_joined (A.hit_reach m.2.2.1.1)
    (A.reach_symmetric (A.reach_old (Nat.le_of_lt m.2.1) (A.hit_reach m.1.1)))⟩

theorem domain_interior {d : Bool} {f x y : Nat} (h : A.FarDomain d f x)
    (lo : rayRank d x≤rayRank d y) (hi : rayRank d y<rayRank d (A.src f)) : A.FarDomain d f y := by
  refine ⟨hi,A.reach_inside h.2 ?_ ?_⟩
  all_goals cases d <;> simp [rayRank] at * <;> omega

theorem domain_predates {d : Bool} {f t : Nat} (h : A.FarDomain d f (A.src t)) : f<t := by
  have live:=h.2 (A.src t) (Nat.min_le_right ..) (Nat.le_max_right ..)
  by_cases early : t<f
  · exact False.elim (live.2 t early rfl)
  · by_cases eq : f=t
    · subst t; exact False.elim (Int.lt_irrefl _ h.1)
    · omega

theorem domain_subtree {d : Bool} {f t y : Nat} (h : A.FarDomain d f (A.src t))
    (g : A.Reach t (A.src t) y) : A.FarDomain d f y := by
  have ft:=A.domain_predates h
  refine ⟨?_,A.reach_joined h.2 (A.reach_old (Nat.le_of_lt ft) g)⟩
  by_cases small : rayRank d y<rayRank d (A.src f)
  · exact small
  · have src:=h.1
    have lo : min (A.src t) y≤A.src f := by cases d <;> simp [rayRank] at * <;> omega
    have hi : A.src f≤max (A.src t) y := by cases d <;> simp [rayRank] at * <;> omega
    exact False.elim ((g _ lo hi).2 f ft rfl)

def farSignature (d : Bool) (S : List Nat) (f : Nat) : List Nat :=
  S.filter fun x=>decide (A.FarDomain d f x)

theorem signature_mem {d : Bool} {S : List Nat} {f x : Nat} :
    x∈A.farSignature d S f ↔ x∈S ∧ A.FarDomain d f x := by simp [farSignature]

/-- Interspersed eligible ranks cannot break a sampled far-domain
signature into multiple column groups. -/
theorem signature_convex {d : Bool} {S : List Nat} {a b c : Nat}
    (ab : rayRank d (A.src a)<rayRank d (A.src b))
    (bc : rayRank d (A.src b)<rayRank d (A.src c))
    (same : A.farSignature d S a=A.farSignature d S c)
    (usedA : ∃x,x∈A.farSignature d S a) (usedB : ∃x,x∈A.farSignature d S b) :
    A.farSignature d S b=A.farSignature d S c := by
  obtain ⟨x,xa⟩:=usedA
  obtain ⟨y,yb⟩:=usedB
  have xc:=A.signature_mem.mp (same ▸ xa)
  have xlo:=(A.signature_mem.mp xa).2.1
  have bin:=A.domain_interior xc.2 (y:=A.src b) (by omega) bc
  have cy:=A.domain_subtree bin (A.signature_mem.mp yb).2.2
  have ya:=A.signature_mem.mpr ⟨(A.signature_mem.mp yb).1,cy⟩
  rw [←same] at ya
  have low:=(A.signature_mem.mp ya).2.1
  have ain:=A.domain_interior (A.signature_mem.mp yb).2 (y:=A.src a) (by omega) ab
  unfold farSignature
  apply List.filter_congr; intro z hz
  apply decide_eq_decide.mpr; constructor
  · intro m;exact A.domain_subtree bin m.2
  · intro m
    have cz:=A.signature_mem.mpr ⟨hz,m⟩
    rw [←same] at cz
    exact A.domain_subtree ain (A.signature_mem.mp cz).2.2

theorem signature_cut {d : Bool} {S : List Nat} {f g t : Nat}
    (same : A.farSignature d S f=A.farSignature d S g)
    (mem : A.src t∈A.farSignature d S f) : g<t :=
  A.domain_predates (A.signature_mem.mp (same ▸ mem)).2

/-- A rank is inside the ordinary inorder span of a selected label set. -/
def InSpan (C : List Nat) (p : Nat) : Prop :=
  ∃l∈C,∃r∈C,l≤p ∧ p≤r

private theorem span_in_domain {d : Bool} {S : List Nat} {f p : Nat}
    (h : InSpan (A.farSignature d S f) p) : A.FarDomain d f p := by
  obtain ⟨l,lh,r,rh,lo,hi⟩:=h
  have left:=(A.signature_mem.mp lh).2
  have right:=(A.signature_mem.mp rh).2
  have lb:=left.1;have rb:=right.1
  cases d with
  | true => exact A.domain_interior left (by simp [rayRank];omega) (by simp [rayRank] at rb ⊢;omega)
  | false => exact A.domain_interior right (by simp [rayRank];omega) (by simp [rayRank] at lb ⊢;omega)

structure SpanRoot (C : List Nat) (t : Nat) : Prop where
  valid : t<n
  inSpan : InSpan C (A.src t)
  earliest : ∀u,u<t→¬InSpan C (A.src u)

private theorem root_exists {d : Bool} {S : List Nat} {f : Nat} (used : ∃s,s∈A.farSignature d S f) :
    ∃t,A.SpanRoot (A.farSignature d S f) t := by
  obtain ⟨s,sm⟩:=used
  have ch:=(A.signature_mem.mp sm).2
  have l:=ch.2 s (Nat.min_le_right ..) (Nat.le_max_right ..)
  obtain ⟨u,un,eq⟩:=A.src_surj s l.1
  have cover : InSpan (A.farSignature d S f) (A.src u) := ⟨s,sm,s,sm,by omega,by omega⟩
  obtain ⟨t,⟨tv,span⟩,early⟩:=leastDate (P:=fun w=>w<n ∧ InSpan (A.farSignature d S f) (A.src w)) ⟨u,un,cover⟩
  exact ⟨t,tv,span,fun v vt hv=>early v vt ⟨by omega,hv⟩⟩

private theorem span_reach {d : Bool} {S : List Nat} {f t x : Nat}
    (root : A.SpanRoot (A.farSignature d S f) t) (hit : x∈A.farSignature d S f) :
    A.Reach t (A.src t) x := by
  obtain ⟨l,lh,r,rh,lo,hi⟩:=root.inSpan
  obtain ⟨_,hx⟩:=A.signature_mem.mp hit
  have ll:=(A.signature_mem.mp lh).2.2 l (Nat.min_le_right ..) (Nat.le_max_right ..)
  have rl:=(A.signature_mem.mp rh).2.2 r (Nat.min_le_right ..) (Nat.le_max_right ..)
  have xl:=hx.2 x (Nat.min_le_right ..) (Nat.le_max_right ..)
  intro z lz rz
  have cover : InSpan (A.farSignature d S f) z := by
    by_cases zx : z≤x
    · by_cases e : z=x
      · exact ⟨x,hit,x,hit,by omega,by omega⟩
      · exact ⟨l,lh,x,hit,by omega,zx⟩
    · exact ⟨x,hit,r,rh,by omega,by omega⟩
  have hz : z<n := by have xn:=xl.1; have rn:=rl.1;omega
  exact ⟨hz,fun v vt eq=>root.earliest v vt (eq ▸ cover)⟩

/-- The whole signature, as a sublist of the fixed sample, is recovered
from a single actual split date, even if the sampled orientation is reversed. -/
theorem signature_from_root {d : Bool} {S : List Nat} {f t : Nat}
    (root : A.SpanRoot (A.farSignature d S f) t) :
    A.farSignature d S f = S.filter (fun x=>decide (A.Reach t (A.src t) x)) := by
  unfold farSignature
  apply List.filter_congr;intro x hx
  apply decide_eq_decide.mpr;constructor
  · exact fun left=>A.span_reach root (A.signature_mem.mpr ⟨hx,left⟩)
  · exact fun r=>A.domain_subtree (A.span_in_domain root.inSpan) r


private def signatureRoot (C : List Nat) : Nat :=
  if yes : ∃t,A.SpanRoot C t then Classical.choose yes else 0

private theorem root_good {d : Bool} {S C : List Nat}
    (present : ∃f,C=A.farSignature d S f ∧ ∃s,s∈C) :
    A.SpanRoot C (A.signatureRoot C) := by
  obtain ⟨f,rfl,used⟩:=present
  have h:=A.root_exists used
  simpa [signatureRoot,h] using Classical.choose_spec h

/-- Unselected roots of used signatures separate selected ranks in both
daughters. Their gap in the sample is unique. -/
private theorem split_root {d : Bool} {S C : List Nat} {u : Nat}
    (present : ∃f,C=A.farSignature d S f) (root : A.SpanRoot C u) (unpicked : A.src u∉S) :
    ∃l∈S,∃r∈S,l<A.src u ∧ A.src u<r ∧ A.Reach u (A.src u) l ∧ A.Reach u (A.src u) r := by
  obtain ⟨f,rfl⟩:=present
  obtain ⟨l,lm,r,rm,lo,hi⟩:=root.inSpan
  have sl:=(A.signature_mem.mp lm).1
  have sr:=(A.signature_mem.mp rm).1
  have ln : l≠A.src u := fun e=>unpicked (e ▸ sl)
  have rn : r≠A.src u := fun e=>unpicked (e ▸ sr)
  exact ⟨l,sl,r,sr,by omega,by omega,A.span_reach root lm,A.span_reach root rm⟩

private def gapLeft (S : List Nat) (p : Nat) := ((S.filter (fun y=>decide (y<p))).max?).getD 0

private theorem gapLeft_prop {S : List Nat} {p : Nat} (w : ∃l∈S,l<p) :
    gapLeft S p∈S ∧ gapLeft S p<p ∧ ∀x∈S,x<p→x≤gapLeft S p := by
  let L:=S.filter (fun y=>decide (y<p))
  have nz : L≠[] := by
    obtain ⟨l,ls,lp⟩:=w
    have mem : l∈L:=List.mem_filter.mpr ⟨ls,decide_eq_true lp⟩
    intro emp; simp [emp] at mem
  have top : L.max?=some (L.max nz) := List.max?_eq_some_max nz
  have fixed : gapLeft S p = L.max nz := by change L.max?.getD 0=_;rw [top];rfl
  rw [fixed]
  have has:=List.max_mem nz
  obtain ⟨mem,fits⟩:=List.mem_filter.mp has
  exact ⟨mem,of_decide_eq_true fits,fun x xs xp=>
    List.le_max_of_mem (List.mem_filter.mpr ⟨xs,decide_eq_true xp⟩ : x∈L)⟩

private def signatureTicket (S C : List Nat) : Sum Nat Nat :=
  let p:=A.src (A.signatureRoot C)
  if p∈S then .inl p else .inr (gapLeft S p)

private def sigSources (S : List Nat) : List (Sum Nat Nat) := S.map Sum.inl ++ S.map Sum.inr

private theorem signatureTicket_mem {d : Bool} {S C : List Nat}
    (used : ∃f,C=A.farSignature d S f ∧ ∃s,s∈C) : A.signatureTicket S C∈sigSources S := by
  have root:=A.root_good used
  let p:=A.src (A.signatureRoot C)
  by_cases sel : p∈S
  · exact (show A.signatureTicket S C=.inl p by simp [signatureTicket,p] at *;assumption <;> rfl) ▸
      (List.mem_append_left _ (List.mem_map_of_mem sel))
  · obtain ⟨l,ls,_,_,lp,_⟩:=A.split_root (d:=d) ⟨used.choose,used.choose_spec.1⟩ root sel
    have belongs:=(gapLeft_prop ⟨l,ls,lp⟩).1
    have eq : A.signatureTicket S C=.inr (gapLeft S p) := by
      change (if p∈S then Sum.inl p else Sum.inr (gapLeft S p))=_;simp [sel]
    rw [eq];exact List.mem_append_right _ (List.mem_map_of_mem belongs)

private theorem distinct_gaps {S : List Nat} {u v l r : Nat}
    (lt : A.src u<A.src v)
    (bExist : ∃x∈S,x<A.src u) (vn : A.src v∉S)
    (lp : l∈S) (lq : l<A.src v) (rp : r∈S) (pr : A.src u<r)
    (lv : A.Reach v (A.src v) l) (ru : A.Reach u (A.src u) r)
    (same : gapLeft S (A.src u)=gapLeft S (A.src v)) : False := by
  have a:=gapLeft_prop (S:=S) (p:=A.src v) ⟨l,lp,lq⟩
  have b:=gapLeft_prop bExist
  have lsmall:=a.2.2 l lp lq
  have no : ¬r<A.src v := by
    intro rv
    have :=a.2.2 r rp rv
    have :=b.2.1
    omega
  have rn : r≠A.src v := fun eq=>vn (eq ▸ rp)
  have small:=b.2.1
  have uv:=(ru (A.src v) (by omega) (by omega)).2
  have vu:=(lv (A.src u) (by omega) (by omega)).2
  rcases Nat.lt_trichotomy u v with le|eq|ge
  · exact vu u le rfl
  · subst v;omega
  · exact uv v ge rfl

theorem signature_count {d : Bool} {S : List Nat} (cs : List (List Nat)) (unique : cs.Nodup)
    (used : ∀C∈cs,∃f,C=A.farSignature d S f ∧ ∃s,s∈C) : cs.length≤2*S.length := by
  have inj {C D : List Nat} (c : C∈cs) (e : D∈cs) (eq : A.signatureTicket S C=A.signatureTicket S D) :
      C=D := by
    have cc:=used C c;have dd:=used D e
    let u:=A.signatureRoot C
    let v:=A.signatureRoot D
    have cu : A.SpanRoot C u:=A.root_good cc
    have dv : A.SpanRoot D v:=A.root_good dd
    have identity (same : u=v) : C=D := by
      obtain ⟨f,cf,_⟩:=cc;obtain ⟨g,dg,_⟩:=dd
      rw [cf] at cu ⊢;rw [dg] at dv ⊢
      rw [A.signature_from_root cu,A.signature_from_root dv,same]
    by_cases un : A.src u∈S <;> by_cases vn : A.src v∈S
    · change (if A.src u∈S then Sum.inl (A.src u) else Sum.inr _)=(if A.src v∈S then Sum.inl (A.src v) else Sum.inr _) at eq
      simp [un,vn] at eq
      exact identity (A.src_inj u v cu.valid dv.valid eq)
    · change (if A.src u∈S then Sum.inl (A.src u) else Sum.inr _)=(if A.src v∈S then Sum.inl (A.src v) else Sum.inr _) at eq
      simp [un,vn] at eq
    · change (if A.src u∈S then Sum.inl (A.src u) else Sum.inr _)=(if A.src v∈S then Sum.inl (A.src v) else Sum.inr _) at eq
      simp [un,vn] at eq
    · change (if A.src u∈S then Sum.inl (A.src u) else Sum.inr _)=(if A.src v∈S then Sum.inl (A.src v) else Sum.inr _) at eq
      simp [un,vn] at eq
      obtain ⟨l,ls,r,rs,lu,ur,lreach,rreach⟩:=A.split_root (d:=d) ⟨cc.choose,cc.choose_spec.1⟩ cu un
      obtain ⟨z,zs,w,ws,zv,vw,zreach,wreach⟩:=A.split_root (d:=d) ⟨dd.choose,dd.choose_spec.1⟩ dv vn
      rcases Nat.lt_trichotomy (A.src u) (A.src v) with uv|same|vu
      · exact False.elim (A.distinct_gaps uv ⟨l,ls,lu⟩ vn zs zv rs ur zreach rreach eq)
      · exact identity (A.src_inj u v cu.valid dv.valid same)
      · exact False.elim (A.distinct_gaps vu ⟨z,zs,zv⟩ un ls lu ws vw lreach wreach eq.symm)
  have nd : (cs.map (A.signatureTicket S)).Nodup :=
    List.pairwise_map.mpr (unique.imp_of_mem (fun ha hb ne same=>ne (inj ha hb same)))
  have cap : cs.map (A.signatureTicket S)⊆sigSources S := by
    intro v hv
    obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hv
    exact A.signatureTicket_mem (used C hC)
  have count:=nd.length_le_of_subset cap
  simp [sigSources] at count
  omega

end
end DequeTraversal.Trace
