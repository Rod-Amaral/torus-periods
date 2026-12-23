import TorusFiveArborOrbitRayPrismMany
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
namespace Torus.Duplex.Circle
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {n m k i j l a b:ℕ}


structure Frame (n:ℕ) where
  large:2≤n
  a:ℕ
  b:ℕ
  paint:ℕ→Loom.B
  distinct:a≠b
  shape:∀u,u=a ∨ u=b → 0<u ∧ u<2*n ∧ (n+u)%2=1
  anti:∀i,i<2*n → paint i≠paint ((i+n)%(2*n))
  flip:∀i j,i<2*n → j<2*n → i≠j →
    (i+j)%(2*n)=a ∨ (i+j)%(2*n)=b → paint i≠paint j

def shade (n i:ℕ):Loom.B:=if 1≤ i ∧ i≤n then 1 else 0

theorem short_mod (I:i<2*n) (J:j<2*n):
    (i+j)%(2*n)= i+j ∨ (i+j)%(2*n)= i+j-2*n ∧ 2*n≤ i+j:=by
  by_cases H:i+j<2*n
  · exact .inl (Nat.mod_eq_of_lt H)
  exact .inr ⟨by rw [Nat.mod_eq_sub_mod (by omega:i+j≥2*n),Nat.mod_eq_of_lt (by omega)],by omega⟩

theorem shade_anti (N:0<n) (I:i<2*n):
    shade n i≠shade n ((i+n)%(2*n)):=by
  have U:=Nat.mod_lt (i+n) (show 0<2*n by omega)
  have H:=short_mod I (by omega:n<2*n)
  unfold shade
  split_ifs <;> first | decide | omega

theorem shade_flip (I:i<2*n) (J:j<2*n)
    (H:(i+j)%(2*n)=1 ∨ (i≠j ∧ (i+j)%(2*n)≤2)):
    shade n i≠shade n j:=by
  have U:=Nat.mod_lt (i+j) (show 0<2*n by omega)
  have T:=short_mod I J
  unfold shade
  split_ifs <;> first | decide | omega

theorem shifted_anti (N:0<n) (i k:ℕ):
    shade n ((i+k)%(2*n))≠shade n (((i+n)%(2*n)+k)%(2*n)):=by
  have T:=shade_anti N (Nat.mod_lt (i+k) (show 0<2*n by omega))
  rw [Nat.mod_add_mod] at T ⊢
  rwa [add_right_comm i n k]

end
end Torus.Duplex.Circle
