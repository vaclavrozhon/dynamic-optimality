import SplayLaminar.CappedHolder
import Mathlib.Tactic

/-! The static lower-ancestor forest has at most twice as many distinct
external owner/target color pairs as colors (plus one null-owner row). -/
namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree SplayLaminar.Arm.Capped SplayTraversal.Fringe Finset
noncomputable section

def boundCode : Option Nat→Nat | none=>0 | some a=>a+1

def Noncross (E : Finset (Nat×Nat)) : Prop :=
  ∀e∈E,∀f∈E,¬(e.1<f.1 ∧ f.1<e.2 ∧ e.2<f.2)

theorem holder_origin (p q : Option Nat) (t : Tree) (y : Nat) (h : (y,q)∈holders p t) :
    y∈t.inorder ∧ (q=p ∨ ∃a∈t.inorder,q=some a) := by
  induction t generalizing p with
  | nil => simp [holders] at h
  | node x l r il ir =>
    simp only [holders,Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with (eq|lh)|rh
    · cases eq
      exact ⟨by simp [inorder],.inl rfl⟩
    · obtain ⟨lm,same|⟨a,am,ass⟩⟩:=il p lh
      · exact ⟨List.mem_append_left _ lm,.inl same⟩
      · exact ⟨List.mem_append_left _ lm,.inr ⟨a,List.mem_append_left _ am,ass⟩⟩
    · obtain ⟨rm,same|⟨a,am,ass⟩⟩:=ir (some x) rh
      · exact ⟨by simp [inorder,rm],.inr ⟨x,by simp [inorder],same⟩⟩
      · exact ⟨by simp [inorder,rm],.inr ⟨a,by simp [inorder,am],ass⟩⟩

theorem holder_direction {p q : Option Nat} {k y : Nat} {l r : Tree}
    (ord : (.node k l r : Tree).Ordered) (h : (y,q)∈holders p (.node k l r)) :
    (y<k → (y,q)∈holders p l) ∧ (k<y → (y,q)∈holders (some k) r) ∧ (y=k→q=p) := by
  obtain ⟨_,_,left,right⟩:=node_bounds ord
  simp only [holders,Multiset.mem_add,Multiset.mem_singleton] at h
  rcases h with (eq|lh)|rh
  · cases eq;exact ⟨fun n=>False.elim (by omega),fun n=>False.elim (by omega),fun _=>rfl⟩
  · have small:=left y (holder_origin _ _ _ _ lh).1
    exact ⟨fun _=>lh,fun gt=>False.elim (by omega),fun same=>False.elim (by omega)⟩
  · have big:=right y (holder_origin _ _ _ _ rh).1
    exact ⟨fun lt=>False.elim (by omega),fun _=>rh,fun same=>False.elim (by omega)⟩

theorem actual_noncross (t : Tree) (ord : t.Ordered) (p : Option Nat)
    (pBelow : ∀v∈t.inorder,boundCode p<v+1)
    {y z : Nat} {a b : Option Nat} (hy : (y,a)∈holders p t) (hz : (z,b)∈holders p t) :
    ¬(boundCode a<boundCode b ∧ boundCode b<y+1 ∧ y<z) := by
  induction t generalizing p with
  | nil => simp [holders] at hy
  | node k l r il ir =>
    obtain ⟨ol,orr,left,right⟩:=node_bounds ord
    obtain ⟨yl,yr,yk⟩:=holder_direction ord hy
    obtain ⟨zl,zr,zk⟩:=holder_direction ord hz
    rintro ⟨ab,byz,yz⟩
    by_cases small:z<k
    · have below:∀v∈l.inorder,boundCode p<v+1:=fun v vm=>pBelow _ (List.mem_append_left _ vm)
      exact il ol p below (yl (by omega)) (zl small) ⟨ab,byz,yz⟩
    by_cases big:k<y
    · have below:∀v∈r.inorder,boundCode (some k)<v+1:=fun v vm=>Nat.add_lt_add_right (right _ vm) _
      exact ir orr (some k) below (yr big) (zr (by omega)) ⟨ab,byz,yz⟩
    by_cases eq:z=k
    · have bEq:=zk eq
      obtain ap|⟨v,vm,av⟩:=(holder_origin _ _ _ _ hy).2
      · rw [ap,bEq] at ab;omega
      · have low:=pBelow v vm
        rw [av,bEq] at ab
        change v+1 < boundCode p at ab
        omega
    · have high:=zr (by omega)
      obtain bk|⟨v,vm,bv⟩:=(holder_origin _ _ _ _ high).2
      · rw [bk] at byz
        change k+1<y+1 at byz
        omega
      · have highv:=right v vm
        rw [bv] at byz
        change v+1<y+1 at byz
        omega

private def lastTarget (E : Finset (Nat×Nat)) (e : Nat×Nat) : Prop :=
  ∀d∈E,d.1=e.1→d.2≤e.2

theorem noncross_card (E : Finset (Nat×Nat)) (h : Noncross E) (up : ∀e∈E,e.1<e.2) :
    E.card ≤ (E.image Prod.fst).card + (E.image Prod.snd).card := by
  classical
  let A:=E.filter (lastTarget E)
  let B:=E.filter (fun e=>¬lastTarget E e)
  have split:A.card+B.card=E.card:=Finset.card_filter_add_card_filter_not _
  have a:A.card≤(E.image Prod.fst).card:=by
    apply Finset.card_le_card_of_injOn Prod.fst (fun e em=>mem_image_of_mem _ (mem_filter.1 em).1)
    intro e em d dm z
    obtain ⟨eok,ef⟩:=mem_filter.1 em
    obtain ⟨dok,df⟩:=mem_filter.1 dm
    exact Prod.ext z (le_antisymm (df e eok z) (ef d dok z.symm))
  have b:B.card≤(E.image Prod.snd).card:=by
    apply Finset.card_le_card_of_injOn Prod.snd (fun e em=>mem_image_of_mem _ (mem_filter.1 em).1)
    intro e em d dm z
    obtain ⟨eok,ef⟩:=mem_filter.1 em
    obtain ⟨dok,df⟩:=mem_filter.1 dm
    have forbid (u v : Nat×Nat) (um:u∈E) (vm:v∈E) (notFinal:¬lastTarget E v)
        (eq:u.2=v.2) : ¬u.1<v.1 := by
      intro lt
      unfold lastTarget at notFinal
      push Not at notFinal
      obtain ⟨w,wm,first,gt⟩:=notFinal
      have step:=up v vm
      exact h u um w wm ⟨by omega,by omega,by omega⟩
    exact Prod.ext (le_antisymm (Nat.le_of_not_gt (forbid d e dok eok ef z.symm))
      (Nat.le_of_not_gt (forbid e d eok dok df z))) z
  omega

def packetEdge (f : Nat→Nat) (e : Edge) : Nat×Nat :=
  (boundCode (e.2.map f),f e.1+1)

def externalPackets (t : Tree) (f : Nat→Nat) : Finset (Nat×Nat) :=
  ((holders none t).toFinset.image (packetEdge f)).filter (fun e=>e.1<e.2)

private theorem bound_map_strict {f : Nat→Nat} (mono : Monotone f) {a b : Option Nat}
    (lt : boundCode (a.map f)<boundCode (b.map f)) : boundCode a<boundCode b := by
  cases a <;> cases b <;> simp [boundCode] at lt ⊢
  exact lt_of_not_ge (fun h=> (Nat.not_lt_of_ge (mono h)) lt)

theorem packet_noncross (t : Tree) (ord : t.Ordered) (f : Nat→Nat) (mono : Monotone f) :
    Noncross (externalPackets t f) := by
  intro e em d dm
  obtain ⟨⟨y,a⟩,ey,rfl⟩:=Finset.mem_image.1 (Finset.mem_filter.1 em).1
  obtain ⟨⟨z,b⟩,dz,rfl⟩:=Finset.mem_image.1 (Finset.mem_filter.1 dm).1
  rintro ⟨A,B,C⟩
  change boundCode (a.map f)<boundCode (b.map f) at A
  change boundCode (b.map f)<f y+1 at B
  change f y+1 < f z+1 at C
  have ylt: y<z := by
    apply lt_of_not_ge
    intro zy
    have:=mono zy
    omega
  have blt:boundCode b<y+1:=by
    cases b with
    | none => simp [boundCode]
    | some x =>
      simp [boundCode] at B ⊢
      exact lt_of_not_ge (fun h=>(Nat.not_lt_of_ge (mono h)) B)
  exact actual_noncross t ord none (fun _ _=>by simp [boundCode]) (Multiset.mem_toFinset.1 ey)
    (Multiset.mem_toFinset.1 dz) ⟨bound_map_strict mono A,blt,ylt⟩

def palette (t : Tree) (f : Nat→Nat) : Finset Nat := (t.inorder.map f).toFinset

private theorem target_palette {t : Tree} {f : Nat→Nat} {y : Nat} (mem : y∈t.inorder) :
    f y+1∈(palette t f).image Nat.succ := Finset.mem_image.2 ⟨f y,List.mem_toFinset.2 (List.mem_map.2 ⟨y,mem,rfl⟩),rfl⟩

theorem external_count (t : Tree) (ord : t.Ordered) (f : Nat→Nat) (mono : Monotone f) :
    (externalPackets t f).card ≤ 2*(palette t f).card+1 := by
  let E:=externalPackets t f
  let U:=(palette t f).image Nat.succ
  have cover:=noncross_card E (packet_noncross t ord f mono) (fun _ em=>(Finset.mem_filter.1 em).2)
  have first:E.image Prod.fst⊆insert 0 U:=by
    intro x xm
    obtain ⟨e,em,rfl⟩:=mem_image.1 xm
    obtain ⟨⟨y,a⟩,h,rfl⟩:=mem_image.1 (mem_filter.1 em).1
    obtain origin|⟨z,zm,own⟩:=(holder_origin _ _ _ _ (Multiset.mem_toFinset.1 h)).2
    · subst a;exact mem_insert_self _ _
    · subst a;exact mem_insert_of_mem (target_palette zm)
  have second:E.image Prod.snd⊆U := by
    intro x xm
    obtain ⟨e,em,rfl⟩:=mem_image.1 xm
    obtain ⟨⟨y,a⟩,h,rfl⟩:=mem_image.1 (mem_filter.1 em).1
    exact target_palette (holder_origin _ _ _ _ (Multiset.mem_toFinset.1 h)).1
  have aa:=card_le_card first
  have bb:=card_le_card second
  have one:=card_insert_le 0 U
  have two:U.card≤(palette t f).card:=card_image_le
  change E.card≤_
  omega

theorem owner_colors_reverse {t : Tree} (ord : t.Ordered) {f : Nat→Nat} (mono : Monotone f)
    {y z : Nat} {a b : Option Nat} (ey : (y,a)∈holders none t) (ez : (z,b)∈holders none t)
    (same : f y=f z) (yz : y<z) (outside : boundCode (b.map f)<f z+1) :
    boundCode (b.map f) ≤ boundCode (a.map f) := by
  by_contra! lt
  have blt:boundCode b<y+1:=by
    cases b with
    | none => simp [boundCode]
    | some b =>
      simp [boundCode] at outside ⊢
      rw [←same] at outside
      exact lt_of_not_ge (fun h=>(Nat.not_lt_of_ge (mono h)) outside)
  exact actual_noncross t ord none (fun _ _=>by simp [boundCode]) ey ez ⟨bound_map_strict mono lt,blt,yz⟩

#print axioms external_count
#print axioms owner_colors_reverse
#print axioms actual_noncross
#print axioms packet_noncross
#print axioms noncross_card
end
end SplayLaminar.Packet
