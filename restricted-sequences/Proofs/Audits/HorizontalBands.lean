import Audits.HorizontalChunks

namespace DequeHorizontal
open DequeMatrix

def pixelOffsets : List (Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap (fun r=>(List.finRange 5).map (fun c=>(r,c)))

def tileCells (m : Matrix) (i j : Nat) : List Pixel :=
  ((pixelOffsets.filter (fun rc=>m (5*i+rc.1.val) (5*j+rc.2.val))).map
    (fun rc=>(rc.1,5*j+rc.2.val)))

private theorem tileNodup (m : Matrix) (i j : Nat) : (tileCells m i j).Nodup := by
  have old : pixelOffsets.Nodup := by decide
  apply List.pairwise_map.mpr
  apply (List.filter_sublist.nodup old).imp
  intro a b ne eq
  have e₁:=congrArg Prod.fst eq
  have e₂:=congrArg Prod.snd eq
  apply ne
  exact Prod.ext e₁ (Fin.ext (Nat.add_left_cancel e₂))

private theorem tileLength (m : Matrix) (i j : Nat) : (tileCells m i j).length≤25 := by
  unfold tileCells;rw [List.length_map]
  exact List.length_filter_le _ _

private theorem tileMem (m : Matrix) (i j : Nat) (a : Pixel) (mem : a∈tileCells m i j) :
    5*j≤a.2 ∧ a.2<5*j+5 ∧ m (5*i+a.1.val) a.2=true := by
  obtain ⟨⟨r,c⟩,old,rfl⟩:=List.mem_map.mp mem
  exact ⟨by simp,by simp, (List.mem_filter.mp old).2⟩

private def tile (m : Matrix) (i n : Nat) (j : Fin n) (nonempty : tileCells m i j≠[]) : Piece m i n where
  lo := j
  hi := j
  ordered := Nat.le_refl _
  bound := j.isLt
  cells := tileCells m i j
  inside a mem := ⟨(tileMem _ _ _ a mem).1,(tileMem _ _ _ a mem).2.1⟩
  actual a mem := (tileMem _ _ _ a mem).2.2
  distinct := tileNodup .. 
  endpoint := by
    obtain ⟨a,mem⟩:=List.exists_mem_of_ne_nil _ nonempty
    exact ⟨a,mem,(tileMem _ _ _ a mem).1⟩
  shape := Or.inr ⟨rfl,tileLength ..⟩

private theorem buildBand (m : Matrix) (i n : Nat) (js : List (Fin n))
    (ord : js.Pairwise (·<·)) :
    ∃G : Packed m i n,
      (G.parts.map (fun a=>a.cells.length)).sum=(js.map (fun j : Fin n=>(tileCells m i j.val).length)).sum ∧
      ∀a∈G.parts,∃j∈js,j.val≤a.lo := by
  classical
  induction js with
  | nil => exact ⟨Packed.empty ..,rfl,by simp [Packed.empty]⟩
  | cons j js ih =>
    obtain ⟨oh,ot⟩:=List.pairwise_cons.mp ord
    obtain ⟨G,cost,cover⟩:=ih ot
    by_cases e : tileCells m i j=[]
    · refine ⟨G,by simpa [e] using cost,?_⟩
      intro a ha
      obtain ⟨j',mem,l⟩:=cover a ha
      exact ⟨j',List.mem_cons_of_mem _ mem,l⟩
    · let t:=tile m i n j e
      have before : ∀a∈G.parts,Before t a := by
        intro a ha;obtain ⟨j',mem,l⟩:=cover a ha
        exact Nat.lt_of_lt_of_le (oh j' mem) l
      refine ⟨G.add t rfl before,?_,?_⟩
      · rw [Packed.add_mass t (show t.lo=t.hi by rfl) G before,cost];rfl
      · intro a ha
        exact ⟨j,List.mem_cons_self,Packed.add_from t rfl G before a ha⟩

noncomputable def band (m : Matrix) (i n : Nat) : Packed m i n :=
  Classical.choose (buildBand m i n (List.finRange n) (List.pairwise_lt_finRange n))

theorem band_mass (m : Matrix) (i n : Nat) :
    ((band m i n).parts.map (fun p=>p.cells.length)).sum=
    ((List.finRange n).map (fun j : Fin n=>(tileCells m i j.val).length)).sum :=
  (Classical.choose_spec (buildBand m i n (List.finRange n) (List.pairwise_lt_finRange n))).1

private theorem filteredLength {α : Type} (xs : List α) (p : α→Bool) :
    (xs.filter p).length=(xs.map (fun x=>if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e,ih] <;> omega

private theorem finSum (n : Nat) (f : Nat→Nat) :
    ((List.finRange n).map (fun j=>f j.val)).sum = sum n f := by
  rw [←range_sum]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp

private theorem flatSum {α : Type} (xs : List α) (f : α→List Nat) :
    (xs.flatMap f).sum=(xs.map (fun x=>(f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem tileMass (m : Matrix) (i j : Nat) :
    (tileCells m i j).length =
    sum 5 (fun a=>sum 5 (fun b=>if m (5*i+a) (5*j+b) then 1 else 0)) := by
  unfold tileCells
  rw [List.length_map,filteredLength]
  unfold pixelOffsets
  rw [List.map_flatMap,flatSum]
  simp only [List.map_map,Function.comp_def]
  rw [←finSum]
  congr 1
  apply List.map_congr_left
  intro a _
  exact finSum 5 (fun b=>if m (5*i+a.val) (5*j+b) then 1 else 0)

theorem partition_mass (m : Matrix) (n : Nat) :
    mass m (5*n) (5*n)=sum n (fun i=>((band m i n).parts.map (fun a=>a.cells.length)).sum) := by
  unfold mass
  rw [block_sum 5 n]
  apply sum_eq_on
  intro i _
  rw [band_mass,finSum n (fun j=>(tileCells m i j).length)]
  calc sum 5 (fun a=>rowSum m (5*i+a) (5*n))
      = sum 5 (fun a=>sum n (fun j=>sum 5 (fun b=>if m (5*i+a) (5*j+b) then 1 else 0))) := by
        apply sum_eq_on;intro a _;unfold rowSum
        exact block_sum 5 n _
    _ = sum n (fun j=>sum 5 (fun a=>sum 5 (fun b=>if m (5*i+a) (5*j+b) then 1 else 0))) :=
      transpose_sum .. 
    _ = _ := sum_eq_on (fun j _=>(tileMass m i j).symm)

end DequeHorizontal
