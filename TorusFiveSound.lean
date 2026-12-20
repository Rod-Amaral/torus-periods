import TorusFiveSparseLine

/-! Any actual collection of five rows passes the two compatibility filters. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → V}

def Even (f : K → V) :=
  ∀ z, (f 0).get z + (f 1).get (z+1) + (f 2).get (z+2) +
    (f 3).get (z+3) + (f 4).get (z+4) = 5

def Legal (f : K → V) :=
  ∀ s : K, s ≠ 0 → ∀ t : K, Rules (fun i => (f i).get (t+s*i))

theorem nz {s : K} (hs : s ∈ slopes) : s ≠ 0 := by
  rintro rfl
  exact (by decide : (0:K) ∉ slopes) hs

theorem triangle (h : Legal f) {i j : K} (ni : 0 ≠ i) (nj : 0 ≠ j) (ij : i ≠ j)
    {s : K} (sn : s ≠ 0) (t : K) :
    tri ((f 0).get t) ((f i).get (t+s*i)) ((f j).get (t+s*j)) = true := by
  have b := (h s sn t).three 0 i j ni nj ij
  rw [mul_zero,add_zero] at b
  simp only [tri,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

theorem make_pair (options : ∀ i, f i ∈ opts) (h : Legal f)
    {i j : K} (ni : 0 ≠ i) (nj : 0 ≠ j) (ij : i ≠ j)
    (b : ∀ z, (f 0).get z + (f i).get (z+i) + (f j).get (z+j) ≤ 5) :
    (⟨f i,f j,(f i).num i+(f j).num j⟩ : Pair) ∈ pairs (f 0) i j := by
  apply List.mem_flatMap.mpr
  refine ⟨f i,options i,List.mem_map.mpr ⟨f j,List.mem_filter.mpr ⟨options j,?_⟩,rfl⟩⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun z _ => decide_eq_true (b z)),?_⟩
  apply List.all_eq_true.mpr
  intro s hs
  have a := triangle h ni nj ij (nz hs) 0
  rw [zero_add,zero_add] at a
  exact Bool.and_eq_true_iff.mpr ⟨a,triangle h ni nj ij (nz hs) 1⟩

theorem run (h : Legal f) : test (f 0) (f 1) (f 2) (f 3) (f 4) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  apply List.all_eq_true.mpr
  intro t _
  have g := sparse_line (h s (nz hs) t) (u:=id) Function.injective_id
  simpa only [id,mul_zero,add_zero] using g

theorem encode (b : Even f) :
    (f 0).num 0 + ((f 1).num 1 + (f 2).num 2) + ((f 3).num 3 + (f 4).num 4) = 7775 := by
  have h0 := b 0
  rw [zero_add,zero_add,zero_add,zero_add] at h0
  simp only [V.num,add_zero]
  have h1 := b 1
  have h2 := b 2
  have h3 := b 3
  have h4 := b 4
  omega

theorem sound (options : ∀ i, f i ∈ opts) (h : Legal f) (b : Even f)
    (ok : check (f 0) = true) : ∀ i, f i = f 0 := by
  have x := make_pair options h (i:=1) (j:=2) (by decide) (by decide) (by decide)
    (fun z => by have := b z;omega)
  have y := make_pair options h (i:=3) (j:=4) (by decide) (by decide) (by decide)
    (fun z => by have := b z;omega)
  unfold check at ok
  have w := List.all_eq_true.mp (List.all_eq_true.mp ok _ x) _ y
  simp only [encode b,beq_self_eq_true,Bool.not_true,run h,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] at w
  intro i
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i;decide +kernel
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact w.1.1.1
  · exact w.1.1.2
  · exact w.1.2
  exact w.2

#print axioms sound
end Torus.Five.Profile.Test
