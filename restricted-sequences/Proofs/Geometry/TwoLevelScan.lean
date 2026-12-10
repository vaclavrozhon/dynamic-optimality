import Geometry.GroupIncidence

/-! Two levels of consecutive fixed intervals. The outer level follows a
preferred path; the inner pieces estimate contacts with a finer partition. -/
namespace DequeSplit
open DequeHeights

abbrev Tiers := List Blocks

def raw (d : Tiers) : Blocks := d.map List.flatten

def coarse (d : Tiers) : Blocks := d.map tops

def tierSizes (d : Tiers) := d.map sizes

def tierFlip (d : Tiers) := d.reverse.map flip

def tierUp (s b : Int) : Tiers → Tiers
  | [] => []
  | c::d => up s b c :: tierUp s (max b (top c.flatten)) d

def tierDown (s b : Int) (d : Tiers) := tierFlip (tierUp s b (tierFlip d))

def Positive (c : Blocks) := ∀x∈c,x≠[]
def TierPositive (d : Tiers) := ∀c∈d,Positive c

theorem top_tops (c : Blocks) (p : Positive c) : top (tops c)=top c.flatten := by
  by_cases empty : c=[]
  · simp [empty,tops]
  · have cc : tops c≠[] := by simpa [tops] using empty
    have rawNon : c.flatten≠[] := by
      obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil c empty
      obtain ⟨y,z⟩ := List.exists_mem_of_ne_nil x (p x m)
      exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨x,m,z⟩)
    apply Int.le_antisymm
    · obtain ⟨x,m,e⟩ := List.mem_map.mp (top_mem cc)
      change top x=top (tops c) at e; rw [←e]; apply le_top; exact List.mem_flatten.mpr ⟨x,m,top_mem (p x m)⟩
    · obtain ⟨x,m,w⟩ := List.mem_flatten.mp (top_mem rawNon)
      exact Int.le_trans (le_top w) (le_top (List.mem_map_of_mem (f:=top) m))

@[simp] theorem tops_coarse (d : Tiers) (p : TierPositive d) : tops (coarse d)=tops (raw d) := by
  simp only [tops,coarse,raw,List.map_map]
  apply List.map_congr_left
  intro c hc; exact top_tops c (p c hc)

@[simp] theorem tierSizes_up (s b : Int) (d : Tiers) : tierSizes (tierUp s b d)=tierSizes d := by
  induction d generalizing b with
  | nil => rfl
  | cons c d ih => simp [tierSizes,tierUp] at ih ⊢; exact ih _

@[simp] theorem raw_tierFlip (d : Tiers) : raw (tierFlip d)=flip (raw d) := by
  simp [raw,tierFlip,flip,List.map_reverse,List.map_map,Function.comp_def,List.reverse_flatten]

@[simp] theorem coarse_tierFlip (d : Tiers) : coarse (tierFlip d)=flip (coarse d) := by
  simp [coarse,tierFlip,flip,List.map_reverse,List.map_map,Function.comp_def,tops,top_reverse]

@[simp] theorem sizes_tierFlip (d : Tiers) : tierSizes (tierFlip d)=(tierSizes d).reverse.map List.reverse := by
  simp [tierSizes,tierFlip,List.map_reverse,List.map_map,Function.comp_def]

@[simp] theorem tierSizes_down (s b : Int) (d : Tiers) : tierSizes (tierDown s b d)=tierSizes d := by
  simp [tierDown,List.map_reverse,List.map_map,Function.comp_def]

theorem tierFlip_pos (d : Tiers) (p : TierPositive d) : TierPositive (tierFlip d) := by
  intro c m; obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
  intro x mx; obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
  simpa using p g (List.mem_reverse.mp mg) z (List.mem_reverse.mp mz)

theorem tierUp_raw (s b : Int) (d : Tiers) (p : TierPositive d) :
    raw (tierUp s b d)=up s b (raw d) := by
  induction d generalizing b with
  | nil => rfl
  | cons c d ih =>
    have hn := p c (by simp)
    have rest := ih (max b (top c.flatten)) (fun x m=>p x (by simp [m]))
    simp only [tierUp,raw,List.map_cons,up,flatten_up s b c hn] at rest ⊢; exact congrArg (List.cons _) rest

theorem tierUp_coarse (s b : Int) (d : Tiers) (p : TierPositive d) (fresh : ∀x∈(raw d).flatten,x<s) :
    coarse (tierUp s b d)=up s b (coarse d) := by
  induction d generalizing b with
  | nil => rfl
  | cons c d ih =>
    have hn := p c (by simp)
    have f : ∀x∈c.flatten,x<s := fun x m=>fresh x (by simp [raw,m])
    have rest := ih (max b (top c.flatten)) (fun x m=>p x (by simp [m])) (fun x m=>fresh x (by simp [raw] at m ⊢; exact Or.inr m))
    simp only [tierUp,coarse,List.map_cons,up,tops_up s b c hn f,top_tops c hn] at rest ⊢
    exact congrArg (List.cons _) rest

theorem tierDown_raw (s b : Int) (d : Tiers) (p : TierPositive d) : raw (tierDown s b d)=down s b (raw d) := by
  simp [tierDown,down,tierUp_raw s b (tierFlip d) (tierFlip_pos d p)]

theorem tierDown_coarse (s b : Int) (d : Tiers) (p : TierPositive d) (fresh : ∀x∈(raw d).flatten,x<s) :
    coarse (tierDown s b d)=down s b (coarse d) := by
  have f : ∀x∈(raw (tierFlip d)).flatten,x<s := by simpa using fresh
  simp [tierDown,down,tierUp_coarse s b (tierFlip d) (tierFlip_pos d p) f]

theorem coarse_fresh {s : Int} (d : Tiers) (p : TierPositive d) (fresh : ∀x∈(raw d).flatten,x<s) :
    ∀y∈(coarse d).flatten,y<s := by
  intro y m
  obtain ⟨q,mq,z⟩ := List.mem_flatten.mp m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mq
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp z
  apply fresh
  exact List.mem_flatten.mpr ⟨c.flatten,List.mem_map_of_mem mc,List.mem_flatten.mpr ⟨a,ma,top_mem (p c mc a ma)⟩⟩

end DequeSplit
