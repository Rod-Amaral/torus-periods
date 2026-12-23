import TorusFiveArborCanopyPath
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

def Safe (p m d:ℕ) (z:ℕ→ℤ) (S:Finset ℕ):Prop :=
  ∀x∈S,∀y∈S,∀i<m,Exact p i ((y:ℤ)-x) → ¬(p:ℤ)^(i+d+1)∣z y-z x

omit [Fact p.Prime] in
theorem safe (Q:Short p m (d+1) z) (L:S⊆range (p^m)) : Safe p m d z S := by
  intro x X y Y i I E
  rw [Nat.add_assoc]
  exact Q _ (mem_range.mp (L X)) _ (mem_range.mp (L Y)) _ I E

omit [Fact p.Prime] in
theorem Safe.pair (Q:Safe p m d z S) (X:x∈S) (Y:y∈level p (j+d) z S x)
    (J:j<m) (N:¬(p:ℤ)^(j+1)∣(y:ℤ)-x) :
    Exact p j ((y:ℤ)-x) ∧ Exact p (j+d) (z y-z x) := by
  obtain ⟨R,D⟩:=mem_filter.mp Y
  have E:Exact p j ((y:ℤ)-x):=by
    refine ⟨?_,N⟩
    by_contra B
    obtain ⟨k,K,V⟩:=order_below B
    exact Q x X y R k (by omega) V ((pow_dvd_pow _ (show k+d+1≤j+d by omega)).trans D)
  exact ⟨E,D,Q x X y R j J E⟩

theorem room (J:j≤a) (L:T⊆range (p^(a+1))) (x:ℕ) :
    p^j*(T.filter (fun y:ℕ=>(p:ℤ)^(j+1)∣(y:ℤ)-x)).card≤p^a := by
  let V:=T.filter (fun y:ℕ=>(p:ℤ)^(j+1)∣(y:ℤ)-x)
  have C:V.card≤(range (p^(a-j))).card:=by
    apply card_le_card_of_injOn (fun y:ℕ=>y/p^(j+1))
    · intro y Y
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (prime p).pos),←pow_add,
        show a-j+(j+1)=a+1 by omega]
      exact mem_range.mp (L (mem_filter.mp Y).1)
    intro u U v W D
    have B:u%p^(j+1)=v%p^(j+1):=(Torus.Digits.mod_nat.mp (mem_filter.mp U).2).symm.trans
      (Torus.Digits.mod_nat.mp (mem_filter.mp W).2)
    have K:=Nat.mod_add_div u (p^(j+1))
    dsimp at D
    rw [B,D,Nat.mod_add_div] at K
    exact K.symm
  rw [card_range] at C
  have R:=Nat.mul_le_mul_left (p^j) C
  rwa [←pow_add,Nat.add_sub_of_le J] at R

end Torus.Chain.Canopy
