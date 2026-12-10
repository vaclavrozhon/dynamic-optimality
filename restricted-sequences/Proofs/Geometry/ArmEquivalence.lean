import Heights.Cartesian

/-! Equality of every interval's complete set of maximizers is preserved by
fresh endpoint record updates, including ties. A cut on a far scan can be
translated to a possibly different integer cut with the very same hits. -/
namespace DequeEquiv
attribute [local instance] Classical.propDecidable

abbrev Word := Nat → Int

def Maximizes (f : Word) (l h x : Nat) : Prop :=
  l≤x ∧ x≤h ∧ ∀ y, l≤y → y≤h → f y ≤ f x

def Equivalent (n : Nat) (f g : Word) :=
  ∀ l h x, h<n → (Maximizes f l h x ↔ Maximizes g l h x)

def atHeight (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0

def Profiles (xs ys : List Int) := xs.length=ys.length ∧ Equivalent xs.length (atHeight xs) (atHeight ys)

def NearRecord (f : Word) (x : Nat) := ∀ y, y<x → f y<f x

def FarRecord (n : Nat) (f : Word) (x : Nat) := ∀ y, x<y → y<n → f y<f x

def FarSelected (n : Nat) (f : Word) (cut : Int) (x : Nat) :=
  FarRecord n f x ∧ cut<f x

theorem Equivalent.refl (n : Nat) (f : Word) : Equivalent n f f := fun _ _ _ _=>Iff.rfl

theorem Equivalent.symm {n f g} (E : Equivalent n f g) : Equivalent n g f := fun l h x bound=>(E l h x bound).symm

theorem Equivalent.trans {n f g k} (E : Equivalent n f g) (D : Equivalent n g k) :
    Equivalent n f k := fun l h x bound=>(E l h x bound).trans (D l h x bound)

private theorem unique_max {f : Word} {l h x : Nat} (lx:l≤x) (xh:x≤h) :
    (∀y,l≤y→y≤h→y≠x→f y<f x) ↔ Maximizes f l h x ∧
      ∀y,Maximizes f l h y→y=x := by
  constructor
  · intro strict
    constructor
    · refine ⟨lx,xh,?_⟩; intro y ly yh
      by_cases same:y=x
      · simp [same]
      · exact Int.le_of_lt (strict y ly yh same)
    · intro y my
      apply Classical.byContradiction; intro ne
      have high := my.2.2 x lx xh
      have low := strict y my.1 my.2.1 ne
      omega
  · rintro ⟨mx,only⟩ y ly yh ne
    have le := mx.2.2 y ly yh
    apply Classical.byContradiction; intro fail
    have eq : f y=f x := by omega
    have my : Maximizes f l h y := ⟨ly,yh,fun i li ih => eq ▸ mx.2.2 i li ih⟩
    exact ne (only y my)

private theorem same_strict {n f g l h x} (E:Equivalent n f g) (hn:h<n) (lx:l≤x) (xh:x≤h) :
    (∀y,l≤y→y≤h→y≠x→f y<f x) ↔ (∀y,l≤y→y≤h→y≠x→g y<g x) := by
  rw [unique_max lx xh,unique_max lx xh]
  constructor
  · rintro ⟨mx,single⟩
    exact ⟨(E _ _ _ hn).mp mx,fun y my=>single _ ((E _ _ _ hn).mpr my)⟩
  · rintro ⟨mx,single⟩
    exact ⟨(E _ _ _ hn).mpr mx,fun y my=>single _ ((E _ _ _ hn).mp my)⟩

theorem same_near_records {n f g x} (E:Equivalent n f g) (xn:x<n) : NearRecord f x ↔ NearRecord g x := by
  have eq := same_strict E xn (Nat.zero_le x) (Nat.le_refl x)
  constructor
  · intro h y yx; exact eq.mp (fun i _ ix ne=>h i (by omega)) y (Nat.zero_le _) (by omega) (by omega)
  · intro h y yx; exact eq.mpr (fun i _ ix ne=>h i (by omega)) y (Nat.zero_le _) (by omega) (by omega)

theorem same_far_records {n f g x} (E:Equivalent n f g) (xn:x<n) : FarRecord n f x ↔ FarRecord n g x := by
  have eq := same_strict E (by omega : n-1<n) (Nat.le_refl x) (by omega : x≤n-1)
  constructor
  · intro h y xy yn
    exact eq.mp (fun i xi ih ne=>h i (by omega) (by omega)) y (by omega) (by omega) (by omega)
  · intro h y xy yn
    exact eq.mpr (fun i xi ih ne=>h i (by omega) (by omega)) y (by omega) (by omega) (by omega)

private theorem greatest (P : Nat→Prop) (n : Nat) :
    (∃i,i<n∧P i) → ∃j,j<n∧P j∧∀i,i<n→P i→i≤j := by
  induction n with
  | zero => rintro ⟨i,lt,_⟩; omega
  | succ n ih =>
    rintro ⟨i,lt,pi⟩
    by_cases last : P n
    · exact ⟨n,by omega,last,fun _ lt _=>by omega⟩
    · have ne : i≠n := fun eq=> last (eq ▸ pi)
      obtain ⟨j,jn,yes,maximal⟩ := ih ⟨i,by omega,pi⟩
      refine ⟨j,by omega,yes,?_⟩
      intro k kn pk
      have ek : k≠n := fun eq=>last (eq ▸ pk)
      exact maximal k (by omega) pk

private def upper (f : Word) : Nat → Int
  | 0 => 0
  | n+1 => max (f n) (upper f n)

private theorem upper_spec (f : Word) (n i : Nat) (lt:i<n) : f i≤upper f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq:i=n
    · subst i; exact Int.le_max_left _ _
    · exact Int.le_trans (ih (by omega)) (Int.le_max_right _ _)

/-- The subset of right records passing a numerical cutoff on f is also a
numerical cutoff on g. The chosen predecessor of the first accepted record
is allowed to be negative. -/
theorem matched_far_cut {n f g} (E:Equivalent n f g) (cut:Int) :
    ∃newCut:Int, ∀x,x<n→(FarSelected n f cut x ↔ FarSelected n g newCut x) := by
  by_cases any : ∃i,i<n∧FarSelected n f cut i
  · obtain ⟨j,jn,yes,last⟩ := greatest (FarSelected n f cut) n any
    have jr := (same_far_records E jn).mp yes.1
    refine ⟨g j-1,?_⟩
    intro x xn
    constructor
    · intro h
      have less := last x xn h
      have xr := (same_far_records E xn).mp h.1
      refine ⟨xr,?_⟩
      by_cases same:x=j
      · subst x; omega
      · have := xr j (by omega) jn; omega
    · rintro ⟨xr,above⟩
      have orig := (same_far_records E xn).mpr xr
      refine ⟨orig,?_⟩
      by_cases same:x=j
      · simpa [same] using yes.2
      · by_cases before:x<j
        · have higher := orig j before jn; have := yes.2; omega
        · have lower := jr x (by omega) xn; omega
  · refine ⟨upper g n,?_⟩
    intro x xn
    constructor
    · intro h; exact False.elim (any ⟨x,xn,h⟩)
    · intro h; have le := upper_spec g n x xn; have := h.2; omega

noncomputable def stamp (f : Word) (hit : Nat→Prop) (fresh : Int) : Word := fun x => if hit x then fresh else f x

/-- Equal positions painted at the new maximum preserve all old and new ties. -/
theorem stamp_equiv {n f g} (E:Equivalent n f g) {P Q:Nat→Prop} (same:∀x,x<n→(P x↔Q x))
    {s t:Int} (sf:∀x,x<n→f x<s) (tg:∀x,x<n→g x<t) :
    Equivalent n (stamp f P s) (stamp g Q t) := by
  have transfer {a b : Word} {U V : Nat→Prop} {m k : Int} (eq:Equivalent n a b)
      (mask:∀x,x<n→(U x↔V x)) (ma:∀x,x<n→a x<m) (kb:∀x,x<n→b x<k) :
      ∀l h x, h<n → Maximizes (stamp a U m) l h x → Maximizes (stamp b V k) l h x := by
    intro l h x hn mx
    obtain ⟨lx,xh,all⟩ := mx
    have xn : x<n := by omega
    by_cases on : U x
    · have vn := (mask x xn).mp on
      refine ⟨lx,xh,?_⟩
      intro y ly yh
      by_cases atY:V y
      · simp [stamp,vn,atY]
      · simpa [stamp,vn,atY] using Int.le_of_lt (kb y (by omega))
    · have nv : ¬V x := fun v=>on ((mask x xn).mpr v)
      have none : ∀y,l≤y→y≤h→¬U y := by
        intro y ly yh uy
        have upper' := all y ly yh
        simp [stamp,on,uy] at upper'
        have lo := ma x xn; omega
      have old : Maximizes a l h x := ⟨lx,xh,by
        intro y ly yh; simpa [stamp,on,none y ly yh] using all y ly yh⟩
      have new' := (eq l h x hn).mp old
      refine ⟨lx,xh,?_⟩
      intro y ly yh
      have notV : ¬V y := fun v=>none y ly yh ((mask y (by omega)).mpr v)
      simpa [stamp,nv,notV] using new'.2.2 y ly yh
  exact fun l h x hn => ⟨transfer E same sf tg l h x hn,
      transfer E.symm (fun x xn=>(same x xn).symm) tg sf l h x hn⟩

/-- Removing a prefix, a suffix, or both is restriction to an interval. -/
theorem interval_equiv {n f g} (E:Equivalent n f g) (off len:Nat) (inside:off+len≤n) :
    Equivalent len (fun i=>f (off+i)) (fun i=>g (off+i)) := by
  have translate (a:Word) (l h x:Nat) :
      Maximizes (fun i=>a (off+i)) l h x ↔ Maximizes a (off+l) (off+h) (off+x) := by
    constructor
    · rintro ⟨lx,xh,upper'⟩
      refine ⟨by omega,by omega,?_⟩
      intro y ly yh
      have eq : off+(y-off)=y := by omega
      simpa only [eq] using upper' (y-off) (by omega) (by omega)
    · rintro ⟨lx,xh,upper'⟩
      exact ⟨by omega,by omega,fun y ly yh=>upper' (off+y) (by omega) (by omega)⟩
  intro l h x hn
  rw [translate,translate]; exact E _ _ _ (by omega)

/-- Values beyond the declared word length play no role. -/
theorem equal_equiv {n f g} (same:∀i,i<n→f i=g i) : Equivalent n f g := by
  intro l h x hn
  constructor
  · rintro ⟨lx,xh,qual⟩
    refine ⟨lx,xh,?_⟩; intro y ly yh
    rw [←same y (by omega),←same x (by omega)]; exact qual y ly yh
  · rintro ⟨lx,xh,qual⟩
    refine ⟨lx,xh,?_⟩; intro y ly yh
    rw [same y (by omega),same x (by omega)]; exact qual y ly yh

@[simp] theorem height_head (x:Int) (xs:List Int) : atHeight (x::xs) 0=x := by simp [atHeight]
@[simp] theorem height_cons (x:Int) (xs:List Int) (i:Nat) : atHeight (x::xs) (i+1)=atHeight xs i := rfl
@[simp] theorem height_tail (xs:List Int) (i:Nat) : atHeight xs.tail i=atHeight xs (i+1) := by
  simp [atHeight,List.getElem?_tail]

theorem height_reverse (xs:List Int) (i:Nat) (lt:i<xs.length) :
    atHeight xs.reverse i=atHeight xs (xs.length-1-i) := by simp only [atHeight,List.getElem?_reverse lt]

@[simp] theorem near_first (f:Word) : NearRecord f 0 := by intro y y0; omega

@[simp] theorem near_cons (x:Int) (xs:List Int) (i:Nat) :
    NearRecord (atHeight (x::xs)) (i+1) ↔ x<atHeight xs i ∧ NearRecord (atHeight xs) i := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by omega),fun y yi=>by simpa using h (y+1) (by omega)⟩
  · rintro ⟨first,sub⟩ y yi
    cases y with
    | zero => simpa using first
    | succ y => simpa using sub y (by omega)

theorem near_reverse (xs:List Int) (i:Nat) (lt:i<xs.length) :
    NearRecord (atHeight xs.reverse) (xs.length-1-i) ↔ FarRecord xs.length (atHeight xs) i := by
  constructor
  · intro h y iy yn
    have less : xs.length-1-y < xs.length-1-i := by omega
    have left := h (xs.length-1-y) less
    rw [height_reverse _ _ (by omega), height_reverse _ _ (by omega)] at left
    have ey : xs.length-1-(xs.length-1-y)=y := by omega
    have ei : xs.length-1-(xs.length-1-i)=i := by omega
    simpa only [ey,ei] using left
  · intro h j jl
    rw [height_reverse _ _ (by omega),height_reverse _ _ (by omega)]
    have ei : xs.length-1-(xs.length-1-i)=i := by omega
    rw [ei]; apply h <;> omega

@[simp] theorem scanFrom_length (s b:Int) (xs:List Int) :
    (DequeHeights.scanFrom s b xs).length=xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [DequeHeights.scanFrom]; split <;> simp [ih]

@[simp] theorem scan_length (s:Int) (xs:List Int) : (DequeHeights.scan s xs).length=xs.length :=
  by cases xs <;> simp [DequeHeights.scan]

/-- Evaluation of the literal left-to-right integer scan at one actual rank. -/
theorem scanFrom_at (s b:Int) (xs:List Int) (i:Nat) (lt:i<xs.length) :
    atHeight (DequeHeights.scanFrom s b xs) i =
      if NearRecord (atHeight xs) i ∧ b<atHeight xs i then s else atHeight xs i := by
  induction xs generalizing b i with
  | nil => simp at lt
  | cons x xs ih =>
    cases i with
    | zero => by_cases first : b<x <;> simp [DequeHeights.scanFrom,first]
    | succ i =>
      have inside : i<xs.length := by simpa using lt
      by_cases first:b<x
      · simp only [DequeHeights.scanFrom,ite_eq_left first,height_cons,near_cons,ih x i inside]
        by_cases r:NearRecord (atHeight xs) i <;> by_cases more:x<atHeight xs i <;>
          simp_all <;> omega
      · simp only [DequeHeights.scanFrom,ite_eq_right first,height_cons,near_cons,ih b i inside]
        by_cases r:NearRecord (atHeight xs) i <;> by_cases more:b<atHeight xs i <;>
          simp_all <;> omega

theorem scan_at (s:Int) (xs:List Int) (i:Nat) (lt:i<xs.length) :
    atHeight (DequeHeights.scan s xs) i =
      if NearRecord (atHeight xs) i then s else atHeight xs i := by
  cases xs with
  | nil => simp at lt
  | cons x xs =>
    cases i with
    | zero => simp [DequeHeights.scan]
    | succ i =>
      have inside : i<xs.length := by simpa using lt
      simp only [DequeHeights.scan,height_cons,near_cons,scanFrom_at s x xs i inside]
      by_cases hit:NearRecord (atHeight xs) i <;> simp [hit]

def scanFar (s b:Int) (xs:List Int) : List Int := (DequeHeights.scanFrom s b xs.reverse).reverse

@[simp] theorem scanFar_length (s b:Int) (xs:List Int) : (scanFar s b xs).length=xs.length := by simp [scanFar]

theorem scanFar_at (s b:Int) (xs:List Int) (i:Nat) (lt:i<xs.length) :
    atHeight (scanFar s b xs) i =
      if FarSelected xs.length (atHeight xs) b i then s else atHeight xs i := by
  unfold scanFar
  rw [height_reverse _ _ (by simpa using lt)]
  simp only [scanFrom_length,List.length_reverse]
  rw [scanFrom_at _ _ _ _ (by simp only [List.length_reverse];omega),near_reverse _ _ lt,
      height_reverse _ _ (by omega)]
  have ei : xs.length-1-(xs.length-1-i)=i := by omega
  rw [ei]; unfold FarSelected
  split <;> rfl

def Fresh (s:Int) (xs:List Int) := ∀x,x<xs.length→atHeight xs x<s

/-- Both literal scans reach the same ranks and their post-states have
identical complete maximizer sets; ties on old and fresh plateaux are included. -/
theorem profiles_near {xs ys:List Int} (E:Profiles xs ys) {s t:Int} (sf:Fresh s xs) (tg:Fresh t ys) :
    Profiles (DequeHeights.scan s xs) (DequeHeights.scan t ys) := by
  obtain ⟨len,eq⟩ := E
  refine ⟨by simp [len],?_⟩
  rw [scan_length]
  have sim := stamp_equiv eq (fun _ i=>same_near_records eq i) sf (fun y yn=>tg y (by omega))
  apply Equivalent.trans (equal_equiv (fun x h=>scan_at s xs x h))
  apply sim.trans
  exact (equal_equiv (fun x h=>scan_at t ys x (by omega))).symm

theorem profiles_far {xs ys:List Int} (E:Profiles xs ys) {s t:Int} (sf:Fresh s xs) (tg:Fresh t ys) (b:Int) :
    ∃b':Int, (∀i,i<xs.length→(FarSelected xs.length (atHeight xs) b i ↔ FarSelected ys.length (atHeight ys) b' i)) ∧
      Profiles (scanFar s b xs) (scanFar t b' ys) := by
  obtain ⟨len,eq⟩ := E
  obtain ⟨b',same⟩ := matched_far_cut eq b
  have masks : ∀i,i<xs.length→(FarSelected xs.length (atHeight xs) b i ↔ FarSelected ys.length (atHeight ys) b' i) := by
    intro i h; simpa only [←len] using same i h
  refine ⟨b',masks,by simp [len],?_⟩
  rw [scanFar_length]
  have sim := stamp_equiv eq masks sf (fun y yn=>tg y (by omega))
  apply Equivalent.trans (equal_equiv (fun x h=>scanFar_at s b xs x h))
  apply sim.trans
  exact (equal_equiv (fun x h=>scanFar_at t b' ys x (by omega))).symm

theorem profiles_tail {xs ys:List Int} (E:Profiles xs ys) : Profiles xs.tail ys.tail := by
  obtain ⟨len,eq⟩ := E
  refine ⟨by simp [len],?_⟩
  rw [List.length_tail]
  by_cases nonempty : xs.length=0
  · intro l h x hn; omega
  have inside : 1+(xs.length-1)≤xs.length := by omega
  have narrowed := interval_equiv eq 1 (xs.length-1) inside
  have point (zs:List Int) : atHeight zs.tail=fun i=>atHeight zs (1+i) := by
    funext i; simp [Nat.add_comm]
  rw [point xs,point ys]; exact narrowed

theorem profiles_pop {xs ys:List Int} (E:Profiles xs ys) {s t:Int} (sf:Fresh s xs) (tg:Fresh t ys) :
    Profiles (DequeHeights.scan s xs).tail (DequeHeights.scan t ys).tail := profiles_tail (profiles_near E sf tg)

private theorem head_maximal (v:Int) (xs:List Int) (fresh:Fresh v xs) (h x:Nat) (hn:h<(v::xs).length) :
    Maximizes (atHeight (v::xs)) 0 h x ↔ x=0 := by
  constructor
  · rintro ⟨_,xh,qual⟩
    cases x with
    | zero => rfl
    | succ x =>
      have top := qual 0 (Nat.zero_le _) (Nat.zero_le _)
      simp only [height_head,height_cons] at top
      have len : (v::xs).length=xs.length+1 := rfl
      have low := fresh x (by omega); omega
  · rintro rfl
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
    intro y _ yh
    cases y with
    | zero => exact Int.le_refl _
    | succ y =>
      have len : (v::xs).length=xs.length+1 := rfl
      simpa only [height_head,height_cons] using Int.le_of_lt (fresh y (by omega))

private theorem skip_head (v:Int) (xs:List Int) (l h x:Nat) :
    Maximizes (atHeight (v::xs)) (l+1) (h+1) (x+1) ↔ Maximizes (atHeight xs) l h x := by
  constructor
  · rintro ⟨lx,xh,qual⟩
    exact ⟨by omega,by omega,fun y ly yh=>by simpa only [height_cons] using qual (y+1) (by omega) (by omega)⟩
  · rintro ⟨lx,xh,qual⟩
    refine ⟨by omega,by omega,?_⟩
    intro y ly yh
    cases y with
    | zero => omega
    | succ y => exact qual y (by omega) (by omega)

theorem profiles_push {xs ys:List Int} (E:Profiles xs ys) {s t:Int} (sf:Fresh s xs) (tg:Fresh t ys) :
    Profiles (s::xs) (t::ys) := by
  obtain ⟨len,eq⟩ := E
  refine ⟨by simp [len],?_⟩
  intro l h x hn
  have size : (s::xs).length=xs.length+1 := rfl
  cases l with
  | zero => rw [head_maximal _ _ sf _ _ hn,head_maximal _ _ tg _ _ (by simpa [len] using hn)]
  | succ l =>
    cases h with
    | zero => simp [Maximizes];omega
    | succ h =>
      cases x with
      | zero => simp [Maximizes]
      | succ x => rw [skip_head,skip_head]; exact eq _ _ _ (by omega)

theorem fresh_scan_at {xs:List Int} {s:Int} (sf:Fresh s xs) {i:Nat} (inside:i<xs.length) :
    atHeight (DequeHeights.scan s xs) i=s ↔ NearRecord (atHeight xs) i := by
  rw [scan_at _ _ _ inside]
  by_cases yes:NearRecord (atHeight xs) i
  · simp [yes]
  · simp [yes,Int.ne_of_lt (sf _ inside)]

theorem fresh_far_at {xs:List Int} {s:Int} (sf:Fresh s xs) (cut:Int) {i:Nat} (inside:i<xs.length) :
    atHeight (scanFar s cut xs) i=s ↔ FarSelected xs.length (atHeight xs) cut i := by
  rw [scanFar_at _ _ _ _ inside]
  by_cases yes:FarSelected xs.length (atHeight xs) cut i
  · simp [yes]
  · simp [yes,Int.ne_of_lt (sf _ inside)]

end DequeEquiv
