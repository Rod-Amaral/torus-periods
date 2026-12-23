import TorusFiveArborLastEnough
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

theorem payout (O:2<p) (H:Feasible p (m+1) (m+1+(c+t)+1) z)
    (K:Together p t z (range (p^(m+1)))) (L:S⊆range (p^m))
    (A:∀x∈S,Good p m t z x) (Q:p^m≤b*S.card):
    p+(m+1)*(p-1)<4*b*p^(c+3):=by
  have W (x:ℕ) (X:x∈S):=(A _ X).deep (mem_range.mp (L X))
  choose! f F using W
  let g:=fun x=>slot p m x (f x)
  have V:S.image g⊆range (p^(m+1)):=by
    intro i I
    obtain ⟨u,U,rfl⟩:=mem_image.mp I
    exact mem_range.mpr (slot_lt (mem_range.mp (L U)) _)
  have B:Rows p m (S.image g):=by
    intro i I j J D
    obtain ⟨u,U,rfl⟩:=mem_image.mp I
    obtain ⟨v,E,rfl⟩:=mem_image.mp J
    exact congrArg g (slot_same (mem_range.mp (L U)) (mem_range.mp (L E)) D)
  refine limit O H V B (K.sub V) ?_ ?_
  · simpa only [forall_mem_image] using F
  have T:Set.InjOn g ↑S:=by
    intro i I j J E
    apply slot_same (α:=f i) (β:=f j) (mem_range.mp (L I)) (mem_range.mp (L J))
    change (p:ℤ)^m∣(g j:ℤ)-g i
    simp [E]
  rwa [card_image_of_injOn T]

theorem blocks (H:Feasible 3 (k+a+1) (k+a+1+(c+(k+a))+1) z)
    (K:Prefix 3 (k+a+1) (k+a) z) (L:Rich k a (paint 3 (k+a) z)):
    3+(k+a+1)*2<12*3^(k+c+3):=by
  have B:=enough H K L
  have Q:3^(k+a)≤(3^k*3)*(catchRows (k+a) z).card:=by
    rw [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ B
  have D:=payout (by decide) H (asTogether K) (filter_subset _ _)
    (fun _ X=>(mem_filter.mp X).2) Q
  change 3+(k+a+1)*2<_ at D
  rw [show 4*(3^k*3)*3^(c+3)=12*3^(k+c+3) by rw [add_assoc k c 3,pow_add _ k];ring] at D
  exact D

end Three

end Last

end Torus.Chain.Canopy
