import Splay.ShortBuffers
import Splay.RelaxedCohortObservedBill

/-! The list filtered from a true resident block contains exactly the
endpoints of its wholly internal physical pairs. -/
namespace DequeSplay.Relaxed.Cohort.ActiveRow
open Forest CohortBudget
open DequeSplay.Cohort (list_adj_parts)
variable {κ : Nat} {H : Trace κ}
noncomputable section
open Classical

def shortWord (a : ActiveRow H) := a.members.filter (fun z=>decide (H.atEndpoint a.donor a.date z))

theorem crossed_member {pre xs post : List Nat} (ord : (pre++xs++post).Pairwise (·<·))
    {x z w : Nat} (xm : x∈xs) (zm : z∈xs) (wm : w∈pre++xs++post) (xw : x≤w) (wz : w≤z) : w∈xs := by
  have a:=List.pairwise_append.mp ord
  rcases List.mem_append.mp wm with bef|aft
  · rcases List.mem_append.mp bef with mid|here
    · have:=(List.pairwise_append.mp a.1).2.2 w mid _ xm;omega
    · exact here
  · have:=a.2.2 z (List.mem_append_right _ zm) w aft;omega

theorem middle_mem (a : ActiveRow H) {x w z : Nat} (xm : x∈a.members) (zm : z∈a.members)
    (root : w∈(H.atTime a.date).roots) (l : x≤w) (r : w≤z) : w∈a.members := by
  obtain ⟨pre,post,eq⟩:=a.path
  have ord:=DequeSplay.Cohort.roots_sorted (H.ordered a.date a.valid.le)
  rw [eq] at ord root
  exact crossed_member ord xm zm root l r

private theorem physical_position (xs : List Nat) (ord : xs.Pairwise (·<·)) {x y : Nat}
    (xm : x∈xs) (ym : y∈xs) (xy : x<y) :
    ∃pre post,xs=pre++x::(xs.filter (fun w=>decide (x<w ∧ w<y))++y::post) := by
  obtain ⟨pre,tail,eq⟩:=List.append_of_mem xm
  rw [eq] at ord ym ⊢
  have A:=List.pairwise_append.mp ord
  have B:=List.pairwise_cons.mp A.2.1
  have Y : y∈tail := by
    rcases List.mem_append.mp ym with bef|aft
    · have:=A.2.2 y bef x (by simp);omega
    · rcases List.mem_cons.mp aft with eq|m
      · omega
      · exact m
  obtain ⟨mid,post,e⟩:=List.append_of_mem Y
  rw [e] at B ⊢
  have C:=List.pairwise_append.mp B.2
  have D:=List.pairwise_cons.mp C.2.1
  let P:=fun w : Nat=>decide (x<w ∧ w<y)
  have p0 : pre.filter P=[] :=List.filter_eq_nil_iff.mpr (fun w m hit=>by
    have l:=A.2.2 w m x (by simp)
    have wxy : x<w ∧ w<y:=of_decide_eq_true hit
    omega)
  have p1 : mid.filter P=mid :=List.filter_eq_self.mpr (fun w m=>by
    apply decide_eq_true
    exact ⟨B.1 _ (List.mem_append_left _ m),C.2.2 _ m y (by simp)⟩)
  have p2 : post.filter P=[] :=List.filter_eq_nil_iff.mpr (fun w m hit=>by
    have l:=D.1 w m
    have wxy : x<w ∧ w<y:=of_decide_eq_true hit
    omega)
  refine ⟨pre,post,?_⟩
  change _=pre++x::(List.filter P _++y::post)
  have px : P x=false:=by simp [P]
  have py : P y=false:=by simp [P]
  simp [List.filter_append,p0,p1,p2,px,py]

private theorem short_interval (a : ActiveRow H) {c z : Nat} (adjacent : (c,z)∈adj a.shortWord) :
    c∈a.members ∧ z∈a.members ∧ c<z ∧ H.atEndpoint a.donor a.date c ∧ H.atEndpoint a.donor a.date z ∧
    (∀u,c<u→u<z→¬H.atEndpoint a.donor a.date u) := by
  obtain ⟨L,R,cut⟩:=list_adj_parts adjacent
  have ci : c∈a.shortWord :=by simp [cut]
  have zi : z∈a.shortWord :=by simp [cut]
  have cf:=List.mem_filter.mp ci
  have zf:=List.mem_filter.mp zi
  have sorted:=a.ordered_members.filter (fun z=>decide (H.atEndpoint a.donor a.date z))
  change a.shortWord.Pairwise (·<·) at sorted
  rw [cut] at sorted
  have S:=List.pairwise_append.mp sorted
  have C:=List.pairwise_cons.mp S.2.1
  have Z:=List.pairwise_cons.mp C.2
  refine ⟨cf.1,zf.1,C.1 z (by simp),of_decide_eq_true cf.2,of_decide_eq_true zf.2,?_⟩
  intro u low high endp
  have orig := endp
  obtain ⟨b,d,_,_,_,_,pair,side⟩:=endp
  have real:=(H.capture_path pair).interior (H.ordered _ a.valid.le)
  have ur : u∈(H.atTime a.date).roots := side.elim (fun eq=>eq ▸ real.1) (fun eq=>eq ▸ real.2.1)
  have ui : u∈a.shortWord :=List.mem_filter.mpr ⟨a.middle_mem cf.1 zf.1 ur low.le high.le,decide_eq_true orig⟩
  rw [cut] at ui
  rcases List.mem_append.mp ui with bef|aft
  · have:=S.2.2 u bef c (by simp);omega
  · rcases List.mem_cons.mp aft with eq|aft
    · omega
    · rcases List.mem_cons.mp aft with eq|aft
      · omega
      · have:=Z.1 u aft;omega

theorem short_observation (a : ActiveRow H) {c z : Nat} (hit : (c,z)∈adj a.shortWord) :
    ∃o:H.ShortObservation,o.left.donor=a.donor ∧ o.left.target=c ∧ o.right.target=z ∧ o.row=a.date := by
  obtain ⟨cm,zm,cz,ce,ze,nxt⟩:=a.short_interval hit
  obtain ⟨l,ld,lc,lr⟩:=a.received c cm
  obtain ⟨r,rd,rz,rr⟩:=a.received z zm
  obtain ⟨pre,post,path⟩:=a.path
  have cr : c∈(H.atTime a.date).roots:=by simp [path,cm]
  have zr : z∈(H.atTime a.date).roots:=by simp [path,zm]
  have ord:=H.ordered a.date a.valid.le
  have no_between {x y w : Nat} (pair : H.Capture a.date x y) (wr : w∈(H.atTime a.date).roots) :
      ¬(x<w ∧ w<y) := by
    intro ⟨xw,wy⟩
    have pr:=(H.capture_path pair).interior ord
    exact H.consecutive_seals (H.capture_path pair) le_rfl a.valid.le
      (H.live_before_death a.valid.le (root_mem pr.1)) xw wy wr
  have gapPair {x y : Nat} (pair : H.Capture a.date x y) (cx : c≤x) (yz : y≤z) :
      H.atEndpoint a.donor a.date x ∧ H.atEndpoint a.donor a.date y := by
    obtain ⟨xr,yr,xy,_⟩:=(H.capture_path pair).interior ord
    obtain ⟨b,bd,bx,br⟩:=a.received x (a.middle_mem cm zm xr cx (xy.le.trans yz))
    obtain ⟨d,dd,dy,dr⟩:=a.received y (a.middle_mem cm zm yr (cx.trans xy.le) yz)
    have eq : H.Capture a.date b.target d.target:=by simpa [bx,dy] using pair
    exact ⟨⟨b,d,bd,dd,br,dr,eq,.inl bx.symm⟩,⟨b,d,bd,dd,br,dr,eq,.inr dy.symm⟩⟩
  have loss : (∃p,H.Capture a.date p c) ∨ ∃p,H.Capture a.date p z := by
    obtain ⟨b,d,_,_,_,_,pair,side⟩:=ce
    rcases side with eq|eq
    · have pair' : H.Capture a.date c d.target:=eq ▸ pair
      have cdt:=((H.capture_path pair').interior ord).2.2.1
      have le : d.target≤z:=by have:=no_between pair' zr;omega
      rcases le.eq_or_lt with same|lt
      · exact .inr ⟨c,same ▸ pair'⟩
      · exact (nxt _ cdt lt (gapPair pair' le_rfl le).2).elim
    · exact .inl ⟨b.target,eq ▸ pair⟩
  have unmatched : ∀w∈H.betweenRoots a.date c z,∀e∈H.pairs a.date,e.1≠w ∧ e.2≠w := by
    intro w wm e em
    have reg : c<w ∧ w<z :=of_decide_eq_true (List.mem_filter.mp wm).2
    have endpoints:=(H.capture_path em).interior ord
    constructor
    · intro eq
      have top:=no_between em zr
      have up : e.2≤z:=by omega
      exact nxt w reg.1 reg.2 (eq ▸ (gapPair em (by omega) up).1)
    · intro eq
      have bot:=no_between em cr
      have lo : c≤e.1:=by omega
      exact nxt w reg.1 reg.2 (eq ▸ (gapPair em lo (by omega)).2)
  have yes : H.pairs a.date≠[] :=by
    obtain ⟨b,d,_,_,_,_,pair,_⟩:=ce
    change (b.target,d.target)∈H.pairs a.date at pair
    exact fun nil=>List.not_mem_nil (nil ▸ pair)
  have pos:=physical_position _ (DequeSplay.Cohort.roots_sorted ord) cr zr cz
  refine ⟨⟨l,r,ld.trans rd.symm,a.date,lr,rr,a.valid,yes,?_,?_,?_,?_,?_,?_,?_⟩,ld,lc,rz,rfl⟩
  · simpa only [lc,rz,ld,Trace.betweenRoots] using cz
  · simpa only [lc,rz,ld,Trace.betweenRoots] using ce
  · simpa only [lc,rz,ld,Trace.betweenRoots] using ze
  · simpa only [lc,rz,ld,Trace.betweenRoots] using nxt
  · simpa only [lc,rz,ld,Trace.betweenRoots] using pos
  · simpa only [lc,rz,ld,Trace.betweenRoots] using loss
  · simpa only [lc,rz,ld,Trace.betweenRoots] using unmatched
end
end DequeSplay.Relaxed.Cohort.ActiveRow
