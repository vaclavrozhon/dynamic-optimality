import Geometry.InitialTree
import Geometry.LookEpochs

/-! Realize online geometric Greedy on updates and nondeleting endpoint
queries with the historical rectangle rule, and count the exact marks. -/
namespace DequeLooks
open DequeHeights DequeGeometry

def ofUpdate : Operation → Action
  | .pushL => .pushL | .pushR => .pushR | .popL => .popL | .popR => .popR

inductive KeyChange : Action → Int → List Int → List Int → Prop where
  | update {op p xs ys} (base : Change op p xs ys) : KeyChange (ofUpdate op) p xs ys
  | lookL (p : Int) (ks : List Int) : KeyChange .lookL p (p::ks) (p::ks)
  | lookR (p : Int) (ks : List Int) : KeyChange .lookR p (ks++[p]) (ks++[p])

def afterDomain (a : Action) (p : Int) (live : Keys) (z : Int) : Prop :=
  match a with
  | .pushL | .pushR => z=p ∨ live z
  | .popL | .popR => z≠p ∧ live z
  | .lookL | .lookR => live z

def domain (a : Action) (p : Int) (xs : List Int) : List Int :=
  match a with
  | .pushL | .pushR => p::xs
  | _ => xs

structure Physical (q : Bool) (H : History) (n : Nat) (a : Action) (p : Int)
    (xs ys : List Int) : Prop where
  change : KeyChange a p xs ys
  updated : ∀z,H.before (n+1) z ↔ afterDomain a p (H.before n) z
  greedy : IsGreedyRow q H p n

private theorem as_update {q : Bool} {H : History} {n : Nat} {op : Operation} {p : Int}
    {xs ys : List Int} (base : Change op p xs ys)
    (out : ∀z,H.before (n+1) z ↔ afterDomain (ofUpdate op) p (H.before n) z)
    (row : IsGreedyRow q H p n) : ActualRow q H n op p xs ys := by
  refine ⟨base,?_,row⟩
  cases op <;> exact out

theorem Physical.next {q : Bool} {H : History} {n : Nat} {a : Action} {p : Int}
    {xs ys : List Int} (r : Physical q H n a p xs ys) (dict : Dictionary H n xs) :
    Dictionary H (n+1) ys := by
  obtain ⟨ch,out,greedy⟩ := r
  cases ch with
  | update b => exact (as_update b out greedy).next dict
  | lookL | lookR => exact ⟨fun z => (out z).trans (dict.active z),dict.sorted⟩

structure Receipt (H : History) (n : Nat) (a : Action) (p : Int) (xs ys : List Int) : Prop where
  sim : step (Int.ofNat (n+1)) a (xs.map (value H n)) = ys.map (value H (n+1))
  fee : price (Int.ofNat (n+1)) a (xs.map (value H n)) = markCount H n (domain a p xs)
  legal : Legal a (xs.map (value H n))
  support : ∀z,H.mark z n → z∈domain a p xs
  nodup : (domain a p xs).Nodup

theorem Physical.receipt {q : Bool} {H : History} {n : Nat} {a : Action} {p : Int}
    {xs ys : List Int} (r : Physical q H n a p xs ys) (D : Dictionary H n xs) :
    Receipt H n a p xs ys := by
  obtain ⟨ch,out,row⟩ := r
  cases ch with
  | @update op _ _ _ base =>
    have ar := as_update base out row
    have nd := rowKeys_nodup ar D
    obtain ⟨s,c,l,sup⟩ := ar.simulates D
    cases op <;> exact ⟨s,c,l,sup,nd⟩
  | lookL p ys =>
    have st := deletion_row_scan q false H p n ys D.active D.sorted row
    obtain ⟨sup,c⟩ := deletion_row_cost q false H p n ys D.active D.sorted row
    exact ⟨st.symm,c.symm,by simp [Legal],sup,D.sorted.imp (fun h => Int.ne_of_lt h)⟩
  | lookR p ys =>
    obtain ⟨act,ord⟩ := reverse_dictionary D
    have st := deletion_row_scan q true H p n ys.reverse act ord row
    obtain ⟨sup,c⟩ := deletion_row_cost q true H p n ys.reverse act ord row
    have scanEq : scan (Int.ofNat (n+1)) ((ys++[p]).map (value H n)).reverse =
        (p :: ys.reverse).map (value H (n+1)) := by simpa [List.map_reverse] using st.symm
    have counts : markCount H n (p::ys.reverse)=markCount H n (ys++[p]) := by
      simpa using markCount_reverse H n (ys++[p])
    refine ⟨?_,?_,by simp [Legal],fun z h => by simpa [domain,Or.comm] using sup z h,
      D.sorted.imp (fun h => Int.ne_of_lt h)⟩
    · change (scan _ _).reverse=_
      rw [scanEq]; simp [List.map_reverse]
    · simpa [price,domain,List.map_reverse,counts] using c.symm

inductive Input : List Int → List (Action × Int) → Prop where
  | nil (xs : List Int) : Input xs []
  | cons {xs ys : List Int} {a : Action} {p : Int} {w : List (Action × Int)}
      (first : KeyChange a p xs ys) (tail : Input ys w) : Input xs ((a,p)::w)

inductive Execution (q : Bool) (H : History) : Nat → List Int → List (Action × Int) → Prop where
  | done (n : Nat) (xs : List Int) : Execution q H n xs []
  | cons {n : Nat} {xs ys : List Int} {a : Action} {p : Int} {w : List (Action × Int)}
      (first : Physical q H n a p xs ys) (tail : Execution q H (n+1) ys w) :
      Execution q H n xs ((a,p)::w)

def program : Nat → List (Action × Int) → DequeLooks.Program
  | _, [] => []
  | n, (a,_)::w => (Int.ofNat (n+1),a)::program (n+1) w

@[simp] theorem program_length (n : Nat) (w : List (Action × Int)) :
    (program n w).length=w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons z w ih => cases z; simp [program,ih]

theorem Execution.points {q : Bool} {H : History} {n : Nat} {xs : List Int}
    {w : List (Action × Int)} (run : Execution q H n xs w) (D : Dictionary H n xs) :
    Valid (xs.map (value H n)) (program n w) ∧
    ∃ points : List (Nat × Int), points.Nodup ∧ points.length=Cost (xs.map (value H n)) (program n w) ∧
      ∀j z,(j,z)∈points ↔ n≤j ∧ j<n+w.length ∧ H.mark z j := by
  induction run with
  | done => exact ⟨trivial,[],by simp,rfl,by simp; omega⟩
  | @cons n xs ys a p w row _ ih =>
    obtain ⟨restricted,later,nd,len,spec⟩ := ih (row.next D)
    have bill := row.receipt D
    have fresh : ∀ x∈xs.map (value H n), x<Int.ofNat (n+1) := by
      rintro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      have := latest_le H n z
      change (latest H n z : Int)<(↑(n+1 : Nat) : Int)
      omega
    let first := rowPoints H n (domain a p xs)
    have mem : ∀j z,(j,z)∈first ↔ j=n ∧ H.mark z n := fun _ _ => point_mem bill.support
    refine ⟨⟨fresh,bill.legal,bill.sim ▸ restricted⟩,first++later,?_,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨point_nodup bill.nodup,nd,?_⟩
      rintro ⟨j,z⟩ early ⟨k,x⟩ late eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have := ((mem j z).mp early).1
      have := ((spec j z).mp late).1
      omega
    · change (first++later).length=price (Int.ofNat (n+1)) a (xs.map (value H n)) +
          Cost (step (Int.ofNat (n+1)) a (xs.map (value H n))) (program (n+1) w)
      rw [bill.sim,bill.fee,List.length_append,len]
      simp [first,rowPoints,markCount]
    · intro j z
      rw [List.mem_append,mem,spec]
      simp only [List.length_cons]
      constructor
      · rintro (⟨rfl,h⟩|⟨a,b,h⟩) <;> exact ⟨by omega,by omega,h⟩
      · rintro ⟨a,b,h⟩
        by_cases eq : j=n
        · exact Or.inl ⟨eq,eq ▸ h⟩
        · exact Or.inr ⟨by omega,by omega,h⟩

theorem append_row (q : Bool) (H : History) (n : Nat) {xs ys : List Int}
    {p : Int} {a : Action} (D : Dictionary H n xs) (ch : KeyChange a p xs ys) :
    ∃G, SamePast n H G ∧ Physical q G n a p xs ys := by
  cases ch with
  | @update op _ _ _ base =>
    obtain ⟨G,past,r⟩ := DequeGeometry.append_row q H n D base
    exact ⟨G,past,.update base,by cases op <;> exact r.dictionary,r.greedy⟩
  | lookL p ks =>
    obtain ⟨G,past,out,marks⟩ := append_search q H n D (p:=p) (by simp)
    exact ⟨G,past,.lookL ..,out,marks⟩
  | lookR p ks =>
    obtain ⟨G,past,out,marks⟩ := append_search q H n D (p:=p) (by simp)
    exact ⟨G,past,.lookR ..,out,marks⟩

private theorem transport {q : Bool} {H G : History} {n : Nat} {a : Action} {p : Int}
    {xs ys : List Int} (same : SamePast (n+1) H G) (row : Physical q H n a p xs ys) :
    Physical q G n a p xs ys := by
  refine ⟨row.change,?_,?_⟩
  · intro z; rw [←same.domain (n+1) (Nat.le_refl _) z,row.updated]
    cases a <;> simp [afterDomain,same.domain n (by omega)]
  · intro z
    exact ((same.marks n (by omega) z).symm.trans (row.greedy z)).trans
      ((same.restrict (show n≤n+1 by omega)).hit q p z)

theorem realize (q : Bool) {xs : List Int} {w : List (Action × Int)} (legal : Input xs w)
    (H : History) (n : Nat) (D : Dictionary H n xs) :
    ∃G, SamePast n H G ∧ Execution q G n xs w := by
  induction legal generalizing n H with
  | nil => exact ⟨H,.refl ..,.done ..⟩
  | @cons xs ys a p w change _ ih =>
    obtain ⟨J,past,row⟩ := append_row q H n D change
    obtain ⟨G,future,rest⟩ := ih J (n+1) (row.next (past.dictionary D))
    exact ⟨G,past.trans (future.restrict (by omega)),.cons (transport future row) rest⟩

theorem points_of_local {D : Nat} (bound : LocalBound D) (q : Bool) (t : SearchTree)
    (order : t.Ordered) {w : List (Action × Int)} (word : Input t.inorder w) :
    ∃G : History, ∃ points : List (Nat × Int), SamePast t.height t.initialHistory G ∧
      Execution q G t.height t.inorder w ∧ points.Nodup ∧
      points.length ≤ D*t.inorder.length+(9*D+8)*w.length ∧
      ∀ j z,(j,z)∈points ↔ t.height≤j ∧ j<t.height+w.length ∧ G.mark z j := by
  have dict := t.initial_dictionary order
  obtain ⟨G,past,run⟩ := realize q word t.initialHistory t.height dict
  obtain ⟨ok,pts,nd,fee,spec⟩ := run.points (past.dictionary dict)
  have cap := arbitrary_cost bound _ _ ok
  exact ⟨G,pts,past,run,nd,by simpa [fee] using cap,spec⟩

end DequeLooks
