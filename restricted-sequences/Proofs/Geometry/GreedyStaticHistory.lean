import Geometry.GreedyStaticPrune
import Geometry.PathRealize

/-! Literal rectangle rows from the prescribed initial dictionary, and the
same rows on the pruned initial dictionary with the native time offset. -/
namespace DequeGeometry.GreedyStatic
open DequePathSearch
noncomputable section
open Classical

theorem record_row {G : History} {now : Nat} {ks : List Int} {x : Int}
    (D : Dictionary G now ks) (live : x∈ks) (row : IsGreedyRow false G x now) (y : Int) :
    G.mark y now ↔ Mark (fun z=>z∈ks) (value G now) x y := by
  rw [row,Hit,stair_iff_strict_latest false G x y now ((D.active _).2 live)]
  by_cases same : y=x
  · subst y
    exact iff_of_true (.inl rfl) (source_mark live)
  rw [or_iff_right same]
  unfold Record Mark value
  constructor
  · rintro ⟨_,inside,rec⟩
    exact ⟨(D.active _).1 inside,fun z m loc ne=>by exact_mod_cast rec z ((D.active _).2 m) loc ne⟩
  · rintro ⟨inside,rec⟩
    exact ⟨Ne.symm same,(D.active _).2 inside,fun z m loc ne=>by exact_mod_cast rec z ((D.active _).1 m) loc ne⟩

abbrev source (keys : List Int) (ranks : List Nat) (i : Nat) : Int :=
  (keys[(ranks[i]?.getD 0)]?).getD 0

theorem real_rows {G : History} {keys : List Int} {s c : Nat} {ranks : List Nat}
    (run : HistoryRun G keys s ranks c) (i : Nat) (it : i<ranks.length) :
    Dictionary G (s+i) keys ∧ source keys ranks i∈keys ∧ IsGreedyRow false G (source keys ranks i) (s+i) := by
  induction run generalizing i with
  | nil=>simp at it
  | @cons s qs c L p R split dict row rest ih=>
    cases i with
    | zero=>
      have eq : source keys (L.length::qs) 0=p:=by simp [source,split]
      rw [eq,Nat.add_zero]
      exact ⟨dict,by simp [split],row⟩
    | succ i=>
      have bound : i<qs.length:=by simpa using it
      have next:=ih i bound
      simpa [source,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

theorem rank_word (ks xs : List Int) (legal : ∀x∈xs,x∈ks) {i : Nat} (it : i<xs.length) :
    source ks (xs.map ks.idxOf) i=xs[i] := by
  have m:=legal xs[i] (List.getElem_mem it)
  have bound : i<(xs.map ks.idxOf).length:=by simpa using it
  have idx : ks.idxOf xs[i]<ks.length:=List.idxOf_lt_length_of_mem m
  simp [source,List.getElem?_eq_getElem bound,List.getElem?_eq_getElem idx,List.getElem_idxOf]

def word (xs : List Int) (i : Nat) := xs[i]?.getD 0

theorem real_from_initial (T : SearchTree) (order : T.Ordered) (xs : List Int)
    (legal : ∀x∈xs,x∈T.inorder) {G : History} {c : Nat} (past : SamePast T.height T.initialHistory G)
    (run : HistoryRun G T.inorder T.height (xs.map T.inorder.idxOf) c) (t : Nat) (early : t≤xs.length) :
    (∀ z∈T.inorder,value G (T.height+t) z=
      heights (fun k=>k∈T.inorder) (T.top T.height) T.height (word xs) t z) ∧
    (t<xs.length→∀z,G.mark z (T.height+t) ↔
      Mark (fun k=>k∈T.inorder) (heights (fun k=>k∈T.inorder) (T.top T.height) T.height (word xs) t)
        (word xs t) z) := by
  have next (j : Nat) (jt : j<xs.length)
      (agree : ∀z∈T.inorder,value G (T.height+j) z=heights (fun k=>k∈T.inorder) (T.top T.height)
        T.height (word xs) j z) (z : Int) :
      G.mark z (T.height+j) ↔ Mark (fun k=>k∈T.inorder)
        (heights (fun k=>k∈T.inorder) (T.top T.height) T.height (word xs) j) (word xs j) z := by
    obtain ⟨D,live,row⟩:=real_rows run j (by simpa using jt)
    have src : source T.inorder (xs.map T.inorder.idxOf) j=word xs j :=by
      simpa [word,List.getElem?_eq_getElem jt] using rank_word _ _ legal jt
    rw [src] at row live
    rw [record_row D live row]
    constructor
    · intro hit
      exact ⟨hit.1,fun v vm loc ne=>by rw [←agree v vm,←agree z hit.1];exact hit.2 _ vm loc ne⟩
    · intro hit
      exact ⟨hit.1,fun v vm loc ne=>by rw [agree v vm,agree z hit.1];exact hit.2 _ vm loc ne⟩
  have all (j : Nat) (jt : j≤xs.length) : ∀z∈T.inorder,value G (T.height+j) z=
      heights (fun k=>k∈T.inorder) (T.top T.height) T.height (word xs) j z := by
    induction j with
    | zero=>
      intro z zm
      simp only [Nat.add_zero,heights]
      have initial:=T.initial_top order z zm
      simpa [value,past.latest_eq,SearchTree.top] using initial
    | succ j ih=>
      intro z zm
      have prev:=ih (by omega)
      have step:=next j (by omega) prev z
      rw [Nat.add_succ,value,latest_succ]
      by_cases m : G.mark z (T.height+j)
      · simp [m,heights,step.mp m]
      · have no:=fun h=>m (step.mpr h)
        simp only [ite_eq_right m,heights,ite_eq_right no]
        exact prev z zm
  exact ⟨all t early,fun jt=>next t jt (all t early)⟩

theorem native_support (T : SearchTree) (order : T.Ordered) (xs : List Int)
    (legal : ∀x∈xs,x∈T.inorder) {G : History} {c : Nat} (past : SamePast T.height T.initialHistory G)
    (run : HistoryRun G T.inorder T.height (xs.map T.inorder.idxOf) c) (t : Nat) (early : t≤xs.length) (y : Int) :
    (∃i,i<t ∧ G.mark y (T.height+i)) ↔ (∃i,i<t ∧ y∈T.searchPath (word xs i)) := by
  have actual : (∃i,i<t ∧ G.mark y (T.height+i)) ↔
      Seen (fun z=>z∈T.inorder) (T.top T.height) T.height (word xs) t y := by
    constructor
    · rintro ⟨i,it,m⟩
      exact ⟨i,it,((real_from_initial T order xs legal past run i (by omega)).2 (by omega) y).mp m⟩
    · rintro ⟨i,it,m⟩
      exact ⟨i,it,((real_from_initial T order xs legal past run i (by omega)).2 (by omega) y).mpr m⟩
  apply actual.trans
  exact T.exact_static_paths order _ _ _ (fun i it=>by
    have lt : i<xs.length:=by omega
    simp only [word,List.getElem?_eq_getElem lt,Option.getD_some]
    exact legal _ (List.getElem_mem lt)) y

end
end DequeGeometry.GreedyStatic
