import TorusFiveArborCuts
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem indexed : Indexed rulebook:=by
  unfold rulebook
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl
    · exact cut10
    · exact cut22
    · exact cut24
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut7
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut9
    · exact cut16
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut12
    · exact cut21
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut11
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut8
    · exact cut19
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut0
    · exact cut6
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut1
    · exact cut14
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut23
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut25
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut28
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut26
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut2
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut4
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut13
  apply appendCut
  · intro d D
    simp only [cuts, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl
    · exact cut15
    · exact cut20
    · exact cut27
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut5
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut3
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut17
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut40
  apply appendCut
  · intro d D
    simp only [cuts, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut45
    · exact extra16
  apply appendCut
  · intro d D
    simp only [cuts, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl
    · exact cut48
    · exact cut50
    · exact cut52
  apply appendCut
  · intro d D
    simp only [cuts, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl
    · exact cut47
    · exact cut51
    · exact extra18
  apply appendCut
  · intro d D
    simp only [cuts, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut53
    · exact extra19
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut31
    · exact cut35
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut34
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut29
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut32
    · exact cut36
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut30
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut33
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut37
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut38
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut41
    · exact cut43
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    exact cut42
  apply appendCut
  · intro d D
    simp only [cuts, blocksAt, List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut39
    · exact cut44
  intro e E
  contradiction

#print axioms indexed

end Torus.Pencil.Fuse.Arbor
