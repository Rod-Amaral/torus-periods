import TorusFiveWingRulebook
import TorusFiveWingHard
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem signed : Authenticated rulebook:=by
  unfold rulebook
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl
    · exact cut10.banned
    · exact cut22.banned
    · exact cut24.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut7.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut9.banned
    · exact cut16.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut12.banned
    · exact cut21.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut11.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut8.banned
    · exact cut19.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut0.banned
    · exact cut6.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut1.banned
    · exact cut14.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut23.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut25.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut28.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut26.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut2.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut4.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut13.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl|rfl
    · exact cut15.banned
    · exact cut18
    · exact cut20.banned
    · exact cut27.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut5.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut3.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut17.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut40.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut45.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl|rfl
    · exact cut46
    · exact cut48.banned
    · exact cut50.banned
    · exact cut52.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut47.banned
    · exact cut51.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut49
    · exact cut53.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut31.banned
    · exact cut35.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut34.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut29.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut32.banned
    · exact cut36.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut30.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut33.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut37.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut38.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut41.banned
    · exact cut43.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl
    · exact cut42.banned
  apply authenticated_cons
  · intro d D
    simp only [blocksAt,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl
    · exact cut39.banned
    · exact cut44.banned
  simp [Authenticated]

#print axioms signed

end Torus.Pencil.Fuse.Wing
