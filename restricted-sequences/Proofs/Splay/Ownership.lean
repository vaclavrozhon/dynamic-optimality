import Splay.RootWitness

/-! Track the exact, unchanged prefix of a key's original private forest.
A pop may append a child to the right; a far cut can only remove a last
child of the global root. -/
namespace DequeSplay
namespace Forest

def nodes : Forest → List (Nat × Forest)
  | .nil => []
  | .cons x X rest => (x,X)::(X.nodes++rest.nodes)

def Has (s : Forest) (x : Nat) (X : Forest) : Prop := (x,X)∈s.nodes

@[simp] theorem has_nil (x : Nat) (X : Forest) : ¬nil.Has x X := by simp [Has,nodes]

@[simp] theorem has_cons {s kids K : Forest} {p x : Nat} :
    (cons p kids s).Has x K ↔ (x=p ∧ K=kids) ∨ kids.Has x K ∨ s.Has x K := by
  simp [Has,nodes,Prod.mk.injEq]

@[simp] theorem has_one {kids K : Forest} {p x : Nat} :
    (one p kids).Has x K ↔ (x=p ∧ K=kids) ∨ kids.Has x K := by simp [one]

@[simp] theorem nodes_append (s r : Forest) : (s++r).nodes=s.nodes++r.nodes := by
  induction s <;> simp_all [nodes,List.append_assoc]

@[simp] theorem has_append {s r K : Forest} {x : Nat} :
    (s++r).Has x K ↔ s.Has x K ∨ r.Has x K := by simp [Has]

@[simp] theorem nodes_keys (s : Forest) : s.nodes.map Prod.fst=s.labels := by
  induction s <;> simp_all [nodes,labels]

theorem has_key {s X : Forest} {x : Nat} (h : s.Has x X) : x∈s.labels := by
  rw [←nodes_keys]; exact List.mem_map_of_mem (f:=Prod.fst) h

theorem has_of_key {s : Forest} {x : Nat} (m : x∈s.labels) : ∃X, s.Has x X := by
  rw [←nodes_keys,List.mem_map] at m
  obtain ⟨⟨y,Y⟩,m,rfl⟩ := m; exact ⟨Y,m⟩

theorem has_descendant {s X : Forest} {x y : Nat}
    (h : s.Has x X) (m : y∈X.labels) : y∈s.labels := by
  induction s with
  | nil => simp at h
  | cons z Z rest ih jh =>
    simp only [has_cons] at h
    rcases h with ⟨rfl,rfl⟩|h|h
    · simp [labels,m]
    · simp [labels,ih h]
    · simp [labels,jh h]

theorem has_unique {s C D : Forest} {x : Nat} (o : s.Ordered)
    (c : s.Has x C) (d : s.Has x D) : C=D := by
  have pairs : s.nodes.Pairwise (fun p q => p.1<q.1) := by
    have order : (s.nodes.map Prod.fst).Pairwise (·<·) := by simpa [Ordered] using o
    exact List.pairwise_map.mp order
  have uniq : ∀ (ns : List (Nat×Forest)), ns.Pairwise (fun p q=>p.1<q.1) →
      (x,C)∈ns → (x,D)∈ns → C=D := by
    intro ns; induction ns with
    | nil => simp
    | cons a ns ih =>
      intro ord mc md
      obtain ⟨less,rest⟩ := List.pairwise_cons.mp ord
      rcases List.mem_cons.mp mc with e|c
      · subst a; rcases List.mem_cons.mp md with e|d
        · exact (congrArg Prod.snd e).symm
        · have h := less _ d; exact (Nat.lt_irrefl _ h).elim
      · rcases List.mem_cons.mp md with e|d
        · subst a; have h := less _ c; exact (Nat.lt_irrefl _ h).elim
        · exact ih rest c d
  exact uniq s.nodes pairs c d

theorem pairing_extends (s : Forest) {x : Nat} {X : Forest} (m : s.Has x X) :
    ∃U, s.pairOff.Has x (X++U) := by
  induction s using pairOff.induct with
  | case1 => simp at m
  | case2 p P => exact ⟨nil,by simpa [pairOff,one] using m⟩
  | case3 a A b B rest ih =>
    simp only [has_cons] at m
    rcases m with ⟨rfl,rfl⟩|m|⟨rfl,rfl⟩|m|m
    · exact ⟨one b B,by simp [pairOff]⟩
    · exact ⟨nil,by simp [pairOff,m]⟩
    · exact ⟨nil,by simp [pairOff]⟩
    · exact ⟨nil,by simp [pairOff,m]⟩
    · obtain ⟨U,h⟩ := ih m; exact ⟨U,by simp [pairOff,h]⟩


def dropLast : Forest → Forest
  | .nil | .cons _ _ .nil => .nil
  | .cons x X rest@(.cons ..) => .cons x X rest.dropLast

theorem dropLast_append (a b : Forest) (ne : b≠.nil) :
    (a++b).dropLast=a++b.dropLast := by
  induction a with
  | nil => rfl
  | cons x X as _ ih =>
    have remaining : as++b≠nil := by cases as <;> simp_all
    change (cons x X (as++b)).dropLast=cons x X (as++b.dropLast)
    cases eq : as++b with
    | nil => contradiction
    | cons y Y bs => simp only [dropLast]; rw [←eq,ih]

@[simp] theorem dropLast_snoc (a : Forest) (y : Nat) (Y : Forest) :
    (a++one y Y).dropLast=a := by
  rw [dropLast_append _ _ (by simp [one])]
  simp [one,dropLast]

theorem root_not_below {s X : Forest} {p z : Nat} (o : s.Ordered)
    (h : s.Has p X) (m : z∈X.labels) : z∉s.roots := by
  induction s with
  | nil => simp [roots]
  | cons a A rest ih jh =>
    change (a :: (A.labels++rest.labels)).Pairwise _ at o
    obtain ⟨low,subs⟩ := List.pairwise_cons.mp o
    obtain ⟨oa,orr,across⟩ := List.pairwise_append.mp subs
    simp only [has_cons] at h
    have sub : z∈A.labels ∨ z∈rest.labels := by
      rcases h with ⟨rfl,rfl⟩|h|h
      · exact .inl m
      · exact .inl (has_descendant h m)
      · exact .inr (has_descendant h m)
    have za := low z (List.mem_append.mpr sub)
    simp only [roots,List.mem_cons]
    rintro (eq|r)
    · omega
    · rcases h with ⟨rfl,rfl⟩|h|h
      · have e := across z m z (root_mem r); omega
      · have e := across z (has_descendant h m) z (root_mem r); omega
      · exact jh orr h r

/-- All child subtrees in K occur, unchanged, as the prefix of p's children. -/
def Prefix (s : Forest) (p : Nat) (K : Forest) := ∃ tail, s.Has p (K++tail)

theorem Prefix.hidden {s K : Forest} {p x : Nat} (keep : s.Prefix p K)
    (o : s.Ordered) (mem : x∈K.labels) : x∉s.roots := by
  obtain ⟨U,h⟩ := keep; exact root_not_below o h (by simp [mem])

end Forest

open Forest
namespace Step

/-- A larger surviving key outside the old prefix prevents the far cut from
removing any member of that prefix. -/
theorem prefix_protected {t a op b p β K} (e : Step t a op b) (pk : a.Prefix p K)
    (o : a.Ordered) (later : t<p) (guard : p<β) (live : β∈a.labels) (outside : β∉K.labels) :
    b.Prefix p K := by
  obtain ⟨U,old⟩ := pk
  cases e with
  | push | pushMax => exact ⟨U,by simp [old]⟩
  | pop kids rest =>
    simp only [has_cons] at old
    rcases old with ⟨eq,_⟩|m|m
    · omega
    · exact ⟨U,by simp [m]⟩
    · obtain ⟨extra,n⟩ := rest.pairing_extends m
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

end Step
end DequeSplay
