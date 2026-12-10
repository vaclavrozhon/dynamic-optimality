import SplayTraversal.StrictDateCounting

/-! The first consumed step of a timestamp block also pays an arriving
cross-block matched edge. Only two mixed pairs per distinct date are needed. -/
namespace SplayTraversal.Physical.Date.Counting

def turns : List Bool → Nat
  | a::b::w => (if a=b then 0 else 1)+turns (b::w)
  | _ => 0

private theorem turns_append (u v : List Bool) :
    turns u+turns v ≤ turns (u++v) ∧ turns (u++v)≤turns u+turns v+1 := by
  match u with
  | [] => simp [turns]
  | [a] =>
    cases v with
    | nil => simp [turns]
    | cons b v => simp [turns];split <;> omega
  | a::b::u =>
    have ih:=turns_append (b::u) v
    simp only [List.cons_append,turns] at *
    omega
termination_by u.length

private theorem turns_run (n : Nat) (d : Bool) : turns (List.replicate n d)=0 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    have h:=turns_run (n+1) d
    simpa only [List.replicate_succ,turns,ite_true,Nat.zero_add] using h

theorem Armored.turns_le {w} (h : Armored w) : turns w≤3 := by
  obtain ⟨a,d,b,c,k,u,v,arm⟩:=h
  have lo:= (turns_append (u++w) v).1
  have mid:=(turns_append u w).1
  have hi:=(turns_append ([a]++List.replicate k d) [b,c]).2
  have start:=(turns_append [a] (List.replicate k d)).2
  rw [arm] at hi
  rw [turns_run] at start
  have one:turns [b,c]≤1:=by cases b <;> cases c <;> decide
  have z:turns [a]=0:=rfl
  omega

private theorem suffix_run {k d b c w n} (u v : List Bool)
    (eq : List.replicate k d++[b,c]=u++w++v) (h : Pick w n) : n≤1 := by
  have p:=((Pick.zero u).append h).append (Pick.zero v)
  simp only [Nat.zero_add,Nat.add_zero,←eq] at p
  have rev : Pick (c::b::List.replicate k d) n:=by simpa using p.rev
  cases rev with
  | skip _ s =>
    have r:=s.boundCount (!d)
    cases b <;> cases d <;> simp_all [List.count_replicate]
  | @pair _ m _ _ _ s =>
    have r:=s.boundCount (!d)
    cases d <;> simp_all [List.count_replicate]

theorem Armored.spent {a w n} (arm : Armored (a::w)) (h : Pick w n) : n≤1 := by
  obtain ⟨x,d,b,c,k,pre,post,eq⟩:=arm
  cases pre with
  | nil =>
    have e : List.replicate k d++[b,c]=w++post := (List.cons.inj eq).2
    exact suffix_run [] post e h
  | cons z pre =>
    have e : List.replicate k d++[b,c]=pre++(a::w)++post := (List.cons.inj eq).2
    exact suffix_run (pre++[a]) post (k:=k) (d:=d) (b:=b) (c:=c) (by simpa [List.append_assoc] using e) h

theorem split_pair (u v : List Bool) {n} (h : Pick (u++v) n) :
    ∃i, Pick u i ∧
      ((∃j, Pick v j ∧ n=i+j) ∨ (∃a tail j, v=a::tail ∧ Pick tail j ∧ n=i+j+1)) := by
  match u with
  | [] => exact ⟨0,.nil,.inl ⟨n,h,by omega⟩⟩
  | [a] =>
    cases v with
    | nil => exact ⟨n,h,.inl ⟨0,.nil,by omega⟩⟩
    | cons b v =>
      cases h with
      | skip _ p => exact ⟨0,.skip a .nil,.inl ⟨_,p,by omega⟩⟩
      | pair _ p => exact ⟨0,.skip a .nil,.inr ⟨b,v,_,rfl,p,by omega⟩⟩
  | a::b::u =>
    cases h with
    | skip _ s =>
      obtain ⟨i,p,q⟩:=split_pair (b::u) v s
      exact ⟨i,.skip a p,q⟩
    | pair ne s =>
      obtain ⟨i,p,q⟩:=split_pair u v s
      refine ⟨i+1,.pair ne p,?_⟩
      rcases q with ⟨j,t,e⟩|⟨z,tail,j,e,t,add⟩
      · exact .inl ⟨j,t,by omega⟩
      · exact .inr ⟨z,tail,j,e,t,by omega⟩
termination_by u.length

private theorem append_group {w u n b} (arm : Armored w)
    (prev : ∀i,Pick u i→i≤b) (hits : Pick (u++w) n) : n≤b+2 := by
  obtain ⟨i,p,h⟩:=split_pair u w hits
  have previous:=prev i p
  rcases h with ⟨j,s,e⟩|⟨a,tail,j,rfl,s,e⟩
  · have cur:=armor_bound arm s;omega
  · have cur:=arm.spent s;omega

structure FirstBlock (x : Cell) (xs : List Cell) where
  pre : List Cell
  post : List Cell
  split : xs=pre++post
  same : ∀a∈pre,a.1=x.1
  lower : ∀a∈post,a.1<x.1

theorem firstBlock {x : Cell} (xs : List Cell)
    (rd : xs.Pairwise (fun a b=>b.1≤a.1)) (le : ∀a∈xs,a.1≤x.1) :
    Nonempty (FirstBlock x xs) := by
  induction xs with
  | nil => exact ⟨⟨[],[],rfl,by simp,by simp⟩⟩
  | cons a xs ih =>
    by_cases eq:a.1=x.1
    · obtain ⟨r⟩:=ih (List.pairwise_cons.mp rd).2 (fun b hb=>le b (.tail _ hb))
      exact ⟨⟨a::r.pre,r.post,congrArg (List.cons a) r.split,
        fun b hb=>by rcases List.mem_cons.mp hb with rfl|m; exact eq;exact r.same b m,r.lower⟩⟩
    · refine ⟨⟨[],a::xs,rfl,by simp,?_⟩⟩
      intro b hb
      have top:=le a (.head _)
      rcases List.mem_cons.mp hb with rfl|m
      · omega
      · have sub:=(List.pairwise_cons.mp rd).1 b m;omega

theorem FirstBlock.arm {x xs} (r : FirstBlock x xs) (sh : EveryPlateau (x::xs)) :
    Armored ((x::r.pre).map Prod.snd) := by
  apply sh [] _ r.post x.1
  · exact congrArg (List.cons x) r.split
  · intro a hm;rcases List.mem_cons.mp hm with rfl|m;rfl;exact r.same a m

theorem FirstBlock.suffix {x xs} (r : FirstBlock x xs) (sh : EveryPlateau (x::xs)) :
    EveryPlateau r.post := by
  intro a b c d e t
  apply sh ((x::r.pre)++a) b c d _ t
  calc
    x::xs = x::(r.pre++r.post) := congrArg (List.cons x) r.split
    _ = _ := by rw [e];simp [List.append_assoc]

theorem FirstBlock.sorted {x xs} (r : FirstBlock x xs)
    (rd : xs.Pairwise (fun a b=>b.1≤a.1)) : r.post.Pairwise (fun a b=>b.1≤a.1) := by
  rw [r.split] at rd;exact (List.pairwise_append.mp rd).2.1

theorem FirstBlock.fewer {x xs} (r : FirstBlock x xs) :
    (dateSet r.post).card+1≤(dateSet (x::xs)).card := by
  have sub:insert x.1 (dateSet r.post) ⊆ dateSet (x::xs):=by
    intro z m
    rw [Finset.mem_insert] at m
    rcases m with rfl|hm
    · simp [dateSet]
    · apply List.mem_toFinset.mpr
      rw [r.split,List.map_cons,List.map_append]
      exact .tail _ (List.mem_append_right _ (List.mem_toFinset.mp hm))
  have nr:x.1∉dateSet r.post:=by
    intro m;obtain ⟨a,am,e⟩:=List.mem_map.mp (List.mem_toFinset.mp m)
    have low:=r.lower a am;omega
  simpa [nr] using Finset.card_le_card sub

private theorem extend_dates (xs : List Cell) (desc : xs.Pairwise (fun a b=>b.1≤a.1))
    (sh : EveryPlateau xs) (u : List Bool) (b : Nat) (prior : ∀i,Pick u i→i≤b)
    {n} (p : Pick (u++xs.map Prod.snd) n) : n≤b+2*(dateSet xs).card := by
  match xs with
  | [] => simpa [dateSet] using prior n (by simpa using p)
  | x::xs =>
    obtain ⟨le,rd⟩:=List.pairwise_cons.mp desc
    obtain ⟨r⟩:=firstBlock xs rd le
    have next : ∀i,Pick (u++(x::r.pre).map Prod.snd) i→i≤b+2 :=
      fun _ m=>append_group (r.arm sh) prior m
    have all : Pick ((u++(x::r.pre).map Prod.snd)++r.post.map Prod.snd) n:=by
      have e:x::xs=(x::r.pre)++r.post:=congrArg (List.cons x) r.split
      rw [List.append_assoc,←List.map_append,←e]; exact p
    have after:=extend_dates r.post (r.sorted rd) (r.suffix sh) _ _ next all
    have fewer:=r.fewer
    omega
termination_by xs.length
decreasing_by
  have e := congrArg List.length r.split
  simp only [List.length_append] at e
  simp only [List.length_cons]
  omega

theorem two_per_date (xs : List Cell) (desc : xs.Pairwise (fun a b=>b.1≤a.1))
    (sh : EveryPlateau xs) {n} (p : Pick (xs.map Prod.snd) n) :
    n≤2*(dateSet xs).card := by
  simpa using extend_dates xs desc sh [] 0 (fun i h=>by cases h;omega) (n:=n) (by simpa using p)

theorem spent_first (x : Cell) (xs : List Cell)
    (desc : (x::xs).Pairwise (fun a b=>b.1≤a.1)) (sh : EveryPlateau (x::xs))
    {n} (p : Pick (xs.map Prod.snd) n) : n+1≤2*(dateSet (x::xs)).card := by
  obtain ⟨le,rd⟩:=List.pairwise_cons.mp desc
  obtain ⟨r⟩:=firstBlock xs rd le
  have prev : ∀i,Pick (r.pre.map Prod.snd) i→i≤1 := fun _ h=>(r.arm sh).spent h
  have full: Pick ((r.pre.map Prod.snd)++r.post.map Prod.snd) n := by simpa only [← List.map_append,←r.split] using p
  have v:=extend_dates r.post (r.sorted rd) (r.suffix sh) _ 1 prev full
  have fewer:=r.fewer
  omega

#print axioms two_per_date
#print axioms spent_first
end SplayTraversal.Physical.Date.Counting
