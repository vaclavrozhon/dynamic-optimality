import SplayTraversal.GapBlockWords

/-! Disjoint mixed-direction frame pairs on monotone timestamp groups. -/
namespace SplayTraversal.Physical.Date.Counting
open Gap.BlockWords

/-- Any choice of nonoverlapping mixed adjacent pairs, including either
alignment of the textbook fixed bottom-up matching. -/
inductive Pick : List Bool → Nat → Prop where
  | nil : Pick [] 0
  | skip {w n} (a : Bool) : Pick w n → Pick (a::w) n
  | pair {w n a b} : a≠b → Pick w n → Pick (a::b::w) (n+1)

theorem Pick.zero (w : List Bool) : Pick w 0 := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .skip a ih

theorem Pick.append {u v i j} (s : Pick u i) (t : Pick v j) : Pick (u++v) (i+j) := by
  induction s with
  | nil => simpa using t
  | skip a _ ih => exact .skip a ih
  | pair ne _ ih => simpa [Nat.add_right_comm] using Pick.pair ne ih

theorem Pick.rev {w n} (h : Pick w n) : Pick w.reverse n := by
  induction h with
  | nil => exact .nil
  | skip a _ ih => simpa using ih.append (.skip a .nil)
  | pair ne _ ih => simpa [List.append_assoc] using ih.append (.pair (Ne.symm ne) .nil)

theorem actual (w : List Bool) : Pick w (fees w) := by
  match w with
  | [] => exact .nil
  | [a] => exact .skip a .nil
  | a::b::w =>
    have tail:=actual w
    by_cases eq:a=b
    · subst b;simpa [fees] using Pick.skip a (.skip a tail)
    · simpa [fees,eq,Nat.add_comm] using Pick.pair eq tail
termination_by w.length

theorem Pick.cut (u v : List Bool) {n} (h : Pick (u++v) n) :
    ∃ (i j : Nat), Pick u i ∧ Pick v j ∧ n ≤ i + j + 1 := by
  match u with
  | [] => exact ⟨0,n,.nil,h,by omega⟩
  | [a] =>
    cases v with
    | nil => exact ⟨n,0,h,.nil,by omega⟩
    | cons b v =>
      cases h with
      | skip _ s => exact ⟨0,_,.skip a .nil,s,by omega⟩
      | pair ne s => exact ⟨0,_,.skip a .nil,.skip b s,by omega⟩
  | a::b::rest =>
    cases h with
    | skip _ s =>
      obtain ⟨i,j,p,q,h⟩:=Pick.cut (b::rest) v s
      exact ⟨i,j,.skip a p,q,h⟩
    | pair ne s =>
      obtain ⟨i,j,p,q,h⟩:=Pick.cut rest v s
      exact ⟨i+1,j,.pair ne p,q,by omega⟩
termination_by u.length

theorem Pick.boundCount {w n} (h : Pick w n) (b : Bool) : n≤w.count b := by
  induction h with
  | nil => simp
  | skip a _ ih => simp [List.count_cons];omega
  | @pair _ _ a c ne _ ih =>
    cases a <;> cases c <;> cases b <;> simp_all

private theorem two_tail {k a b d n} (h : Pick ([a,b]++List.replicate k d) n) : n≤1 := by
  cases h with
  | skip _ s =>
    have h:=s.boundCount (!d)
    cases b <;> cases d <;> simp_all [List.count_replicate]
  | @pair _ m _ _ _ s =>
    have h:=s.boundCount (!d)
    cases d <;> simp_all [List.count_replicate]

/-- Any contiguous factor of one arbitrary first step, a straight spine,
and two final directions (the losing leaf and its outgoing side). -/
def Armored (w : List Bool) : Prop :=
  ∃(a d b c : Bool) (k : Nat) (pre post : List Bool),
    [a]++List.replicate k d++[b,c]=pre++w++post

theorem Armored.factor {u w : List Bool} (arm : Armored w) (p s : List Bool)
    (eq : w=p++u++s) : Armored u := by
  obtain ⟨a,d,b,c,k,x,y,e⟩:=arm
  exact ⟨a,d,b,c,k,x++p,s++y,by rw [e,eq];simp [List.append_assoc]⟩

theorem armor_nil : Armored [] := ⟨false,false,false,false,0,[],[false,false,false],rfl⟩

theorem armor_single (x : Bool) : Armored [x] := ⟨x,false,false,false,0,[],[false,false],rfl⟩

theorem Pick.dropOne {a w n} (h : Pick (a::w) n) : ∃m, Pick w m ∧ n ≤ m+1 := by
  cases h with
  | skip _ t => exact ⟨_,t,by omega⟩
  | pair _ t => exact ⟨_,.skip _ t,by omega⟩

theorem armor_bound {w n} (sh : Armored w) (h : Pick w n) : n≤2 := by
  obtain ⟨a,d,b,c,k,pre,post,eq⟩:=sh
  have full:=((Pick.zero pre).append h).append (Pick.zero post)
  simp only [Nat.zero_add,Nat.add_zero,←eq] at full
  change Pick (a::(List.replicate k d++[b,c])) n at full
  obtain ⟨m,t,le⟩:=full.dropOne
  have rev : Pick ([c,b]++List.replicate k d) m := by simpa using t.rev
  have one:=two_tail rev
  omega

abbrev Cell := Int × Bool

def EveryPlateau (xs : List Cell) : Prop :=
  ∀(pre mid post : List Cell) (date : Int), xs=pre++mid++post →
    (∀x∈mid,x.1=date) → Armored (mid.map Prod.snd)

def dateSet (xs : List Cell) : Finset Int := (xs.map Prod.fst).toFinset

private theorem lower_tail {xs : List Cell} (x : Cell)
    (sorted : xs.Pairwise (fun a b=>b.1≤a.1)) (below : ∀a∈xs,a.1≤x.1) :
    ∃pre post,xs=pre++post ∧ (∀a∈pre,a.1=x.1) ∧ (∀a∈post,a.1<x.1) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨headS,restS⟩:=List.pairwise_cons.mp sorted
    have le:=below a (.head _)
    by_cases eq:a.1=x.1
    · obtain ⟨pre,post,m,h,g⟩:=ih restS (fun b hb=>below b (.tail _ hb))
      exact ⟨a::pre,post,by simp [m],fun z hz=> by rcases List.mem_cons.mp hz with rfl|zmem; exact eq; exact h _ zmem,g⟩
    · refine ⟨[],a::xs,rfl,by simp,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hm
      · omega
      · have sub:=headS b hm;omega

theorem pairs_in_dates_precise (xs : List Cell) (desc : xs.Pairwise (fun a b=>b.1≤a.1))
    (sh : EveryPlateau xs) {n} (h : Pick (xs.map Prod.snd) n) : n+(if xs=[] then 0 else 1) ≤ 3*(dateSet xs).card := by
  match xs with
  | [] => cases h; simp [dateSet]
  | x::xs =>
    obtain ⟨le,rd⟩:=List.pairwise_cons.mp desc
    obtain ⟨pre,post,eq,same,lower⟩:=lower_tail x rd le
    have full : x::xs=(x::pre)++post:=by simp [eq]
    have hom : Armored ((x::pre).map Prod.snd) :=
      sh [] (x::pre) post x.1 (by simpa using full) (by intro z hz;rcases List.mem_cons.mp hz with rfl|hm; rfl;exact same _ hm)
    have split : Pick (((x::pre).map Prod.snd)++post.map Prod.snd) n := by
      simpa only [← List.map_append,←full] using h
    obtain ⟨i,j,pi,pj,hij⟩:=Pick.cut _ _ split
    have left:=armor_bound hom pi
    have sorted:post.Pairwise (fun a b=>b.1≤a.1):=by
      rw [full] at desc;exact (List.pairwise_append.mp desc).2.1
    have good:EveryPlateau post:=by
      intro a b c d e t
      apply sh ((x::pre)++a) b c d _ t
      rw [full,e];simp [List.append_assoc]
    have right:=pairs_in_dates_precise post sorted good pj
    have small:insert x.1 (dateSet post) ⊆ dateSet (x::xs):=by
      intro y ym
      rw [Finset.mem_insert] at ym
      rw [full]
      rcases ym with rfl|p
      · simp [dateSet]
      · exact List.mem_toFinset.mpr (by rw [List.map_append]; exact List.mem_append_right _ (List.mem_toFinset.mp p))
    have notin:x.1∉dateSet post:=by
      intro mem
      obtain ⟨a,hm,he⟩:=List.mem_map.mp (List.mem_toFinset.mp mem)
      have l:=lower a hm;omega
    have size:=Finset.card_le_card small
    rw [Finset.card_insert_of_notMem notin] at size
    simp only [List.cons_ne_nil,ite_false]
    by_cases empty:post=[]
    · have f:x::xs=x::pre:=by simpa [empty] using full
      have exactBlock:=armor_bound hom (f ▸ h)
      omega
    · rw [if_neg empty] at right
      omega
termination_by xs.length
decreasing_by subst_vars; simp_all

theorem pairs_in_dates (xs : List Cell) (desc : xs.Pairwise (fun a b=>b.1≤a.1))
    (sh : EveryPlateau xs) {n} (h : Pick (xs.map Prod.snd) n) : n≤3*(dateSet xs).card := by
  have := pairs_in_dates_precise xs desc sh h
  omega

theorem actual_mixed_nonempty (xs : List Cell) (ne : xs≠[])
    (desc : xs.Pairwise (fun a b=>b.1≤a.1)) (sh : EveryPlateau xs) :
    fees (xs.map Prod.snd).reverse+1≤3*(dateSet xs).card := by
  have p:Pick (xs.map Prod.snd) (fees (xs.map Prod.snd).reverse):=by
    simpa using (actual (xs.map Prod.snd).reverse).rev
  simpa [ne] using pairs_in_dates_precise xs desc sh p

theorem actual_mixed (xs : List Cell) (desc : xs.Pairwise (fun a b=>b.1≤a.1))
    (sh : EveryPlateau xs) : fees (xs.map Prod.snd).reverse≤3*(dateSet xs).card := by
  have p:Pick (xs.map Prod.snd) (fees (xs.map Prod.snd).reverse):=by
    simpa using (actual (xs.map Prod.snd).reverse).rev
  exact pairs_in_dates xs desc sh p

#print axioms actual_mixed
end SplayTraversal.Physical.Date.Counting
