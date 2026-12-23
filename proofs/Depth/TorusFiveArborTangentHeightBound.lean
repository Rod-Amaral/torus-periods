import TorusFiveArborTangentCheap
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}
variable {z : ℕ → ℤ} {d : ℕ} {w : ℕ × ZMod p}
variable {W : Finset (ℕ × ZMod p)}

variable {c l : ℕ} {S : Finset ℕ}

theorem pressure (O : 2<p) (H : Feasible p (m+1) (m+1+(c+m)+1) z)
    (K : Together p m z (range (p^(m+1)))) (L : S ⊆ range (p^m))
    (A : ∀ x∈S, long_pair p m z x) (Q : p^m ≤ l*S.card) :
    p+(m+1)*(p-1) < 4*l*p^(c+3) := by
  have W (u) (X : u∈S) : ∃ α:ZMod p,DeepPair p m m z (slot p m u α) := by
    obtain ⟨x,y,N,D⟩ := A _ X
    exact ⟨x,slot p m u y,slot_lt (mem_range.mp (L X)) _,slot_exact N,D⟩
  choose! g G' using W
  let h := fun x => slot p m x (g x)
  have V : S.image h ⊆ range (p^(m+1)) := by
    intro i I
    obtain ⟨u,U',rfl⟩ := mem_image.mp I
    exact mem_range.mpr (slot_lt (mem_range.mp (L U')) _)
  have B : Rows p m (S.image h) := by
    intro i I j J D
    obtain ⟨u,U',rfl⟩ := mem_image.mp I
    obtain ⟨v,E,rfl⟩ := mem_image.mp J
    exact congrArg h (slot_same (mem_range.mp (L U')) (mem_range.mp (L E)) D)
  refine Last.limit O H V B (K.sub V) ?_ ?_
  · simpa only [forall_mem_image] using G'
  have T : Set.InjOn h ↑S := by
    intro i I j J E
    apply slot_same (α:=g i) (β:=g j) (mem_range.mp (L I)) (mem_range.mp (L J))
    change (p:ℤ)^m∣(h j:ℤ)-h i
    simp [E]
  rwa [card_image_of_injOn T]

def fixed (p m : ℕ) [Fact p.Prime] (z : ℕ → ℤ) :=
  (range (p^m)).filter (fun u => #(shades (paint p m z u))<2)

/-- A growing height penalty for odd primes at least five. No two colors
    are required to occur in every last input group. -/
theorem height (O : 4<p) (H : Feasible p (m+1) (m+1+(c+m)+1) z)
    (K : Together p m z (range (p^(m+1))))
    (V : ∀ u < p^m, 2 ≤ #(shades (paint p m z u))) :
    p+(m+1)*(p-1) < 4*p^(c+3+#(tones m (paint p m z))) := by
  have Q := few m (paint p m z)
  have A (u) (X : u ∈ winners m (paint p m z)) : long_pair p m z u :=
    long_of_cheap H O K (mem_range.mp (mem_filter.mp X).1)
      (V u (mem_range.mp (mem_filter.mp X).1)) (mem_filter.mp X).2
  have B := pressure (by omega) H K (filter_subset _ _) A Q
  rw [pow_add p (c+3),mul_comm (p^(c+3)),←mul_assoc]
  exact B

theorem exceptions (O : 4<p) (H : Feasible p (m+1) (m+1+(c+m)+1) z)
    (K : Together p m z (range (p^(m+1))))
    (D : 2*p^p*#(fixed p m z) ≤ p^m) :
    p+(m+1)*(p-1) < 8*p^(c+3+p) := by
  let W := winners m (paint p m z)
  let S := W \ fixed p m z
  have L : S ⊆ range (p^m) := sdiff_subset.trans (filter_subset _ _)
  have A (u) (X : u∈S) : long_pair p m z u := by
    obtain ⟨B,C⟩ := mem_sdiff.mp X
    apply long_of_cheap H O K (mem_range.mp (L X)) _ (mem_filter.mp B).2
    exact le_of_not_gt (fun Y => C (mem_filter.mpr ⟨L X,Y⟩))
  have J : #(tones m (paint p m z)) ≤ p := by
    simpa only [ZMod.card] using card_le_univ (tones m (paint p m z))
  have Q : p^m ≤ p^p*W.card :=
    (few m (paint p m z)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (prime p).pos J))
  have R : W.card ≤ S.card + #(fixed p m z) := by
    have := le_card_sdiff (t:=W) (s:=fixed p m z)
    unfold S
    omega
  have E := Nat.mul_le_mul_left (2*p^p) R
  rw [mul_add,mul_assoc 2 _ W.card] at E
  have T : p^m ≤ 2*p^p*S.card := by omega
  have B := pressure (by omega) H K L A T
  rw [pow_add p (c+3)]
  exact lt_of_lt_of_eq B (by ring)

#print axioms height
#print axioms exceptions
end
end Torus.Chain.Canopy.Tangent
