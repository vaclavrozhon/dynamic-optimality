import Splay.RelaxedMatchGeometry

namespace DequeSplay.Relaxed
open Forest
variable {κ : Nat} {L : List (Nat×Nat)}

namespace Step

theorem root_after {t a op b w} (e : Step κ t a op L b) (hw : op.Root w) : b.Global w := by
  cases e with
  | push x s =>
    have h : x=w := by simpa [Op.Root,Op.Far] using hw
    subst x; exact ⟨.nil,_,rfl⟩
  | pushMax x s =>
    have h : x=w := by simpa [Op.Root,Op.Far] using hw
    subst x; exact ⟨_,.nil,rfl⟩
  | shift pre kids Y p y =>
    have h : y=w := by simpa [Op.Root,Op.Far] using hw
    subst y; exact ⟨_,Y,rfl⟩
  | pop => simp [Op.Root,Op.Far] at hw

theorem survives {t a op b w} (e : Step κ t a op L b) (mw : w∈a.labels) (early : t<w) :
    w∈b.labels := by
  cases e with
  | push | pushMax => simp [one,labels,mw]
  | shift => simpa [one,labels,List.append_assoc] using mw
  | pop kids rest _ =>
    simp only [labels,List.mem_cons] at mw
    simp only [labels_append,SpineMatch.labels_after]
    rcases mw with h|h
    · omega
    · exact h

theorem parked_step {t a op b w z} (e : Step κ t a op L b) (old : a.Parked w z)
    (mw : w∈a.labels) (early : t<w) (lt : w<z) (no : ¬op.Far z) : b.Parked w z := by
  rcases old with ⟨nr,owners⟩
  cases e with
  | push x s future small =>
    have ineq := small _ mw
    constructor
    · simp only [one,roots,List.mem_cons,List.not_mem_nil,or_false]; omega
    · intro u m
      simp only [one,edges,List.append_nil,List.mem_append,List.mem_map,Prod.mk.injEq] at m
      rcases m with ⟨_,h,_,rfl⟩|m
      · exact (nr h).elim
      · exact owners u m
  | pushMax x s =>
    have ne : x≠z := fun h=>no (.inr (congrArg Op.pushMax h))
    constructor
    · simp [one,roots,nr,Ne.symm ne]
    · simpa [one,edges,roots] using owners
  | shift pre kids Y p y =>
    have ne : y≠z := fun h=>no (.inl (congrArg Op.shift h))
    constructor
    · simp only [roots_append,one,roots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at nr ⊢
      grind
    · intro u m; apply owners u
      simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
        List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at m ⊢
      grind
  | pop kids rest _ =>
    have noChild : z∉kids.roots := by
      intro h
      have m : (t,z)∈(cons t kids rest.before).edges := by
        simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq]
        exact .inl (.inl ⟨z,h,trivial,rfl⟩)
      have hle := owners t m; omega
    constructor
    · simp only [roots_append,List.mem_append]
      rintro (h|h)
      · exact noChild h
      · exact nr (List.mem_cons_of_mem _ (rest.roots_after _ h))
    · intro u m
      simp only [edges_append,List.mem_append,SpineMatch.edges_after] at m
      rcases m with m|m|m
      · exact owners u (by simp [edges,m])
      · exact owners u (by simp [edges,m])
      · exact (nr (List.mem_cons_of_mem _ (rest.links_inputs _ _ m).2)).elim

theorem prefix_protected {t a op b p β K} (e : Step κ t a op L b) (pk : a.Prefix p K)
    (o : a.Ordered) (later : t<p) (guard : p<β) (live : β∈a.labels) (outside : β∉K.labels) :
    b.Prefix p K := by
  obtain ⟨U,old⟩ := pk
  cases e with
  | push | pushMax => exact ⟨U,by simp [old]⟩
  | pop kids rest _ =>
    simp only [has_cons] at old
    rcases old with ⟨eq,_⟩|m|m
    · omega
    · exact ⟨U,by simp [m]⟩
    · obtain ⟨extra,n⟩ := rest.extends_children m
      exact ⟨U++extra,by simp only [append_assoc] at n; simp [n]⟩
  | shift pre kids Y x y =>
    by_cases eq : p=x
    · subst x
      have same : K++U=kids++one y Y := has_unique o old (by simp)
      have ne : U≠nil := by
        intro empty; subst U; simp at same
        have o' : (pre.labels ++ p :: (kids++one y Y).labels).Pairwise (·<·) := by
          simpa only [Forest.Ordered,labels_append,one,labels,List.append_nil] using o
        have before : ∀z∈pre.labels,z<p := fun z m=>(List.pairwise_append.mp o').2.2 z m p List.mem_cons_self
        simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons] at live
        rcases live with h|eq|h
        · have := before _ h; omega
        · omega
        · apply outside; rw [same]; simpa [one,labels] using h
      have cut := congrArg dropLast same
      rw [dropLast_append _ _ ne,dropLast_snoc] at cut
      exact ⟨U.dropLast,by simp [cut]⟩
    · simp only [has_append,has_one] at old ⊢
      rcases old with m|⟨pEq,_⟩|m|⟨pEq,eC⟩|m
      · exact ⟨U,by simp [m]⟩
      · contradiction
      · exact ⟨U,by simp [m]⟩
      · exact ⟨U,by simp [pEq,eC]⟩
      · exact ⟨U,by simp [m]⟩

theorem keep_of_ne {t a op b x} (e : Step κ t a op L b) (m : x∈a.labels) (ne : t≠x) :
    x∈b.labels := by
  cases e with
  | push | pushMax => simp [one,labels,m]
  | shift => simpa [one,labels,List.append_assoc] using m
  | pop kids rest _ =>
    simp only [labels,List.mem_cons] at m
    exact (by simpa using m.resolve_left (Ne.symm ne))

theorem origin {t a op b x} (e : Step κ t a op L b) (m : x∈b.labels) :
    x∈a.labels ∨ op.Born x := by
  cases e with
  | push y s =>
    simp only [one,labels,List.append_nil,List.mem_cons] at m
    rcases m with rfl|m
    · exact .inr (.inl rfl)
    · exact .inl m
  | pushMax y s =>
    simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with m|rfl
    · exact .inl m
    · exact .inr (.inr rfl)
  | shift => exact .inl (by simpa [one,labels,List.append_assoc] using m)
  | pop => exact .inl (by simp [labels] at m ⊢; exact .inr m)

theorem born {t a op b x} (e : Step κ t a op L b) (h : op.Born x) :
    t<x ∧ x∉a.labels ∧ x∈b.labels := by
  cases e with
  | push y s future small =>
    have eq : y=x := by simpa [Op.Born] using h
    subst x; exact ⟨future,fun m=>Nat.lt_irrefl _ (small _ m),by simp [one,labels]⟩
  | pushMax y s future big =>
    have eq : y=x := by simpa [Op.Born] using h
    subst x; exact ⟨future,fun m=>Nat.lt_irrefl _ (big _ m),by simp [one,labels]⟩
  | shift | pop => simp [Op.Born] at h

theorem min_born_lt {t a b x y} (s : Step κ t a (.push x) L b) (m : y∈a.labels) : x<y := by
  cases s with
  | push _ _ _ small => exact small _ m

theorem between_origin {t a b op p x z} (s : Step κ t a op L b)
    (pLive : p∈a.labels) (zLive : z∈a.labels) (px : p<x) (xz : x<z)
    (xLive : x∈b.labels) : x∈a.labels := by
  rcases s.origin xLive with m|birth
  · exact m
  · rcases birth with eq|eq
    · subst op
      have := s.min_born_lt pLive; omega
    · subst op
      cases s with
      | pushMax _ _ _ big => have := big z zLive; omega

theorem not_between_birth {t s op u a x b} (step : Step κ t s op L u) (born : op.Born x)
    (small : a∈s.labels) (large : b∈s.labels) (ax : a<x) (xb : x<b) : False := by
  cases step with
  | push y _ _ lt =>
    have eq : y=x := by simpa [Op.Born] using born
    have := lt a small; omega
  | pushMax y _ _ lt =>
    have eq : y=x := by simpa [Op.Born] using born
    have := lt b large; omega
  | shift | pop => simp [Op.Born] at born

end Step
namespace Trace
theorem survives_until (H : Trace κ) {i j x : Nat} (ij : i≤j) (endClock : j≤H.n)
    (alive : x∈(H.atTime i).labels) (early : j≤x) : x∈(H.atTime j).labels :=
  interval_induction (P:=fun t=>x∈(H.atTime t).labels) ij alive
    (fun t _ h m=> (H.step t (by omega)).survives m (by omega))

theorem parked_until (H : Trace κ) {i j w x : Nat} (ij : i≤j) (endClock : j≤H.n)
    (atRoot : (H.atTime i).Global w) (early : j≤w) (lt : w<x)
    (no : ∀t,i≤t→t<j→¬(H.op t).Far x) : (H.atTime j).Parked w x := by
  have start := parked_at_root atRoot (H.ordered i (by omega)) lt
  apply interval_induction ij start
  intro t lo hi old
  have live := H.survives_until lo (by omega) (global_live atRoot) (by omega)
  exact (H.step t (by omega)).parked_step old live (by omega) lt (no t lo hi)

theorem protected_until (H : Trace κ) {i j p β : Nat} {K : Forest}
    (ij : i≤j) (endClock : j≤H.n) (early : j≤p) (guard : p<β)
    (old : (H.atTime i).Prefix p K) (live : β∈(H.atTime i).labels) (outside : β∉K.labels) :
    (H.atTime j).Prefix p K := by
  apply interval_induction ij old
  intro t lo hi ft
  have mt := H.survives_until lo (by omega) live (by omega)
  exact (H.step t (by omega)).prefix_protected ft (H.ordered _ (by omega)) (by omega) guard mt outside

/-- Starting immediately after the small key's root occurrence, a visit of b
followed by a visit of x before a departs forces an individual far event of x
strictly before the first visit. Both visits are pre-operation states. -/
theorem root_switch (H : Trace κ) {u v t a x b : Nat}
    (uv : u≤v) (vt : v≤t) (valid : t≤H.n) (early : t≤a)
    (ax : a<x) (xb : x<b) (small : (H.atTime u).Global a)
    (xLive : x∈(H.atTime u).labels)
    (large : b∈(H.atTime v).roots) (returnX : x∈(H.atTime t).roots) :
    ∃f, u≤f ∧ f<v ∧ (H.op f).Far x := by
  apply Classical.byContradiction
  intro none
  have pk := H.parked_until uv (by omega) small (by omega) ax
    (fun t lo hi h=>none ⟨t,lo,hi,h⟩)
  have xv := H.survives_until uv (by omega) xLive (by omega)
  obtain ⟨p,K,hp,hx,ed⟩ := (H.atTime v).parent_of_hidden xv pk.1
  have px := owner_lt (H.ordered v (by omega)) hp (root_mem hx)
  have ap := pk.2 p ed
  have bExt : b∉K.labels :=
    fun m => root_not_below (H.ordered v (by omega)) hp m large
  have start : (H.atTime v).Prefix p K := ⟨.nil,by simpa using hp⟩
  have keep := H.protected_until vt valid (by omega) (show p<b by omega) start (root_mem large) bExt
  exact keep.hidden (H.ordered t valid) (root_mem hx) returnX

theorem global_witness (H : Trace κ) {i j w z : Nat} (ij : i≤j) (valid : j≤H.n)
    (atRoot : (H.atTime i).Global w) (guard : j≤w) (lt : w<z)
    (visit : z∈(H.atTime j).roots) : ∃f, i≤f ∧ f<j ∧ (H.op f).Far z := by
  apply Classical.byContradiction; intro none
  have no : ∀t,i≤t→t<j→¬(H.op t).Far z := fun t a b c=>none ⟨t,a,b,c⟩
  have persist : ∀t,i≤t→t≤j→w∈(H.atTime t).labels ∧ (H.atTime t).Parked w z := by
    intro t
    induction t with
    | zero =>
      intro h hj; have e : i=0 := by omega
      subst i; exact ⟨global_live atRoot,parked_at_root atRoot (H.ordered 0 (by omega)) lt⟩
    | succ t ih =>
      intro h hj; by_cases eq : i=t+1
      · subst i; exact ⟨global_live atRoot,parked_at_root atRoot (H.ordered _ (by omega)) lt⟩
      · have ⟨mw,pk⟩ := ih (by omega) (by omega)
        have step := H.step t (by omega)
        exact ⟨step.survives mw (by omega),step.parked_step pk mw (by omega) lt (no _ (by omega) (by omega))⟩
  exact (persist j ij (by omega)).2.1 visit

def Tag (H : Trace κ) (t x f : Nat) : Prop :=
  f<t ∧ (H.op f).Root x ∧ ∀u, f<u → u<t → ¬(H.op u).Root x

theorem live_before_death (H : Trace κ) {t x} (v : t≤H.n) (m : x∈(H.atTime t).labels) : t≤x := by
  apply Nat.le_of_not_gt; intro old
  have hn := interval_induction (P:=fun j=>x∈(H.atTime j).labels) v m
    (fun j lo hi current=>(H.step j hi).keep_of_ne current (by omega))
  simp [H.finish,labels] at hn

theorem exists_birth (H : Trace κ) {t x} (v : t≤H.n) (m : x∈(H.atTime t).labels) :
    ∃b, b<t ∧ (H.op b).Born x := by
  induction t with
  | zero => simp [H.start,labels] at m
  | succ t ih =>
    rcases (H.step t (by omega)).origin m with m|b
    · obtain ⟨b,h,born⟩ := ih (by omega) m
      exact ⟨b,by omega,born⟩
    · exact ⟨t,by omega,b⟩

theorem birth_unique (H : Trace κ) {a b x} (va : a<H.n) (vb : b<H.n)
    (ba : (H.op a).Born x) (bb : (H.op b).Born x) : a=b := by
  have rule : ∀u v, u<H.n → v<H.n → (H.op u).Born x → (H.op v).Born x → ¬u<v := by
    intro u v hu hv bu bv lt
    have first := (H.step u hu).born bu
    have last := (H.step v hv).born bv
    exact last.2.1 (H.survives_until (by omega : u+1≤v) (by omega) first.2.2 (by omega))
  have := rule a b va vb ba bb; have := rule b a vb va bb ba; omega

theorem tag_after (H : Trace κ) {x i j} (ij : i<j) (hit : (H.op i).Root x) :
    ∃f, i≤f ∧ H.Tag j x f := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases atEnd : (H.op j).Root x
    · exact ⟨j,by omega,by omega,atEnd,fun u l r=>by omega⟩
    · have lt : i<j := by
        apply Nat.lt_of_le_of_ne (by omega)
        rintro rfl; exact atEnd hit
      obtain ⟨f,lo,proper,hf,no⟩ := ih lt
      refine ⟨f,lo,by omega,hf,?_⟩
      intro u hfu hu
      by_cases eq : u=j
      · simpa [eq] using atEnd
      · exact no _ hfu (by omega)

theorem tag_exists (H : Trace κ) {x t} (v : t≤H.n) (m : x∈(H.atTime t).labels) :
    ∃f, H.Tag t x f := by
  obtain ⟨b,hb,e⟩ := H.exists_birth v m
  obtain ⟨f,_,tag⟩ := H.tag_after hb e.root
  exact ⟨f,tag⟩

theorem tag_unique (H : Trace κ) {t x f g} (hf : H.Tag t x f) (hg : H.Tag t x g) : f=g := by
  obtain ⟨ft,hitf,nf⟩ := hf; obtain ⟨gt,hitg,ng⟩ := hg
  have h1 : ¬f<g := fun lt=>nf g lt gt hitg
  have h2 : ¬g<f := fun lt=>ng f lt ft hitf
  omega

/-- On the true near spine, the larger root has a later tag, supplied by an
individual far operation (including a maximum admission). -/
theorem increasing_tags (H : Trace κ) {t p x a f} (v : t≤H.n) (px : p<x)
    (pRoot : p∈(H.atTime t).roots) (xRoot : x∈(H.atTime t).roots)
    (ha : H.Tag t p a) (hf : H.Tag t x f) : a<f ∧ (H.op f).Far x := by
  have pt := H.live_before_death v (root_mem pRoot)
  obtain ⟨at',ea,_⟩ := ha
  have globalP := (H.step a (by omega)).root_after ea
  obtain ⟨g,lo,hi,far⟩ := H.global_witness (by omega : a+1≤t) v globalP pt px xRoot
  obtain ⟨ft,ef,no⟩ := hf
  have gf : g≤f := Nat.le_of_not_gt (fun h=>no _ h hi (.inr far))
  have pl := H.survives_until (by omega : a+1≤f) (by omega) (global_live globalP) (by omega)
  refine ⟨by omega,?_⟩
  rcases ef with ep|far
  · have e := H.step f (by omega)
    rw [ep] at e
    have := e.min_born_lt pl
    omega
  · exact far

def Capture (H : Trace κ) (v p z : Nat) : Prop := (p,z)∈H.pairs v


theorem capture_path (H : Trace κ) {v p z} (pair : H.Capture v p z) :
    (H.atTime v).Consecutive p z := by
  by_cases valid : v<H.n
  · have s:=H.step v valid
    change (p,z)∈H.pairs v at pair
    generalize a : H.atTime v = A at *
    generalize o : H.op v = O at *
    generalize l : H.pairs v = M at *
    generalize b : H.atTime (v+1)=B at *
    cases s with
    | push | pushMax | shift => simp at pair
    | pop kids m bound =>
      obtain ⟨pre,P,Z,post,eq⟩:=m.consecutive pair
      exact ⟨cons v kids pre,P,Z,post,by rw [eq]; rfl⟩
  · exact False.elim (by change (p,z)∈H.pairs v at pair; rw [H.outside v (by omega)] at pair; simp at pair)

theorem between_cut (H : Trace κ) {i j p x z} (ij : i≤j) (valid : j≤H.n)
    (early : j≤p) (px : p<x) (xz : x<z) (pLive : p∈(H.atTime i).labels)
    (zLive : z∈(H.atTime i).labels) (xLive : x∈(H.atTime j).labels) :
    x∈(H.atTime i).labels := by
  have walk := interval_induction (P:=fun k=> x∈(H.atTime k).labels → x∈(H.atTime i).labels)
    ij (fun h=>h) (fun k ik kj old m=>old <| (H.step k (by omega)).between_origin
      (H.survives_until ik (by omega) pLive (by omega))
      (H.survives_until ik (by omega) zLive (by omega)) px xz m)
  exact walk xLive

theorem capture_seals (H : Trace κ) {v p x z t} (pair : H.Capture v p z)
    (vt : v≤t) (valid : t≤H.n) (early : t≤p) (px : p<x) (xz : x<z) :
    x∉(H.atTime t).roots := by
  obtain ⟨pr,zr,_,K,own,outside,interior⟩ :=
    (H.capture_path pair).interior (H.ordered v (by omega))
  intro xr
  have old := H.between_cut vt valid early px xz (root_mem pr) (root_mem zr) (root_mem xr)
  have kept : (H.atTime v).Prefix p K := ⟨.nil,by simpa using own⟩
  have hidden := H.protected_until vt valid early (show p<z by omega) kept (root_mem zr) outside
  exact hidden.hidden (H.ordered t valid) (interior x old px xz) xr

theorem consecutive_seals (H : Trace κ) {v p x z t}
    (path : (H.atTime v).Consecutive p z) (vt : v≤t) (valid : t≤H.n)
    (early : t≤p) (px : p<x) (xz : x<z) : x∉(H.atTime t).roots := by
  obtain ⟨pr,zr,_,K,own,outside,interior⟩ := path.interior (H.ordered v (by omega))
  intro xr
  have old := H.between_cut vt valid early px xz (root_mem pr) (root_mem zr) (root_mem xr)
  have kept : (H.atTime v).Prefix p K := ⟨.nil,by simpa using own⟩
  have hidden := H.protected_until vt valid early (show p<z by omega) kept (root_mem zr) outside
  exact hidden.hidden (H.ordered t valid) (interior x old px xz) xr

theorem consecutive_successor_mono (H : Trace κ) {v t c z y}
    (old : (H.atTime v).Consecutive c z) (now : (H.atTime t).Consecutive c y)
    (vt : v≤t) (valid : t≤H.n) : z≤y := by
  obtain ⟨cr,yr,cy,_⟩ := now.interior (H.ordered t valid)
  have tc := H.live_before_death valid (root_mem cr)
  exact Nat.le_of_not_gt (fun small=>H.consecutive_seals old vt valid tc cy small yr)

end Trace
end DequeSplay.Relaxed
