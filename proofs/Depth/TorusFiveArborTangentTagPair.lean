import TorusFiveArborTangentTree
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

def long_pair (p m : ℕ) [Fact p.Prime] (z : ℕ → ℤ) (u : ℕ) :=
  ∃ x y : ZMod p, y ≠ x ∧ (p:ℤ)^(m+m) ∣ z (slot p m u y)-z (slot p m u x)

def tag (m : ℕ) (z : ℕ → ℤ) (u : ℕ) (x y : F) (w : ℕ × F) :=
  ∃ d, 0<d ∧ d<m ∧ w.1=m-d ∧
    Exact p (m+d) (z (slot p m u y)-z (slot p m u x)) ∧
    Full p m d z w.2 (slot p m u x) (slot p m u y) ∧
    slope (fun i => tint p (m+d) z (slot p m u i)) x y=w.2

theorem full_option (H : Feasible p (m+1) n z) (K : Together p m z (range (p^(m+1))))
    (X : u<p^m) (Q : Full p m d z r (slot p m u x) (slot p m u y))
    (R : r≠0) (D : 0<d) (V : d≤m) :
    (m-d,r) ∈ options m (paint p m z) u (paint p m z u x) := by
  refine opt.mpr ⟨by dsimp;omega,R,?_⟩
  intro v Y ξ T W γ E
  have B := W.slots (by omega:m-d<m) x γ
  have A : slot p m v γ ≠ slot p m u y := by
    intro I
    have B' := (B.exact T).2
    rw [I] at B'
    exact B' ((pow_dvd_pow _ (by omega:m-d+1≤m)).trans Q.1.1)
  apply Q.alone H (slot_lt X _) (slot_lt X _) (slot_lt Y _) A (.inl R)
  apply B.meets T (by omega)
  · rw [Nat.sub_add_cancel V]
    exact K _ (mem_range.mpr (slot_lt X _)) _ (mem_range.mpr (slot_lt Y _))
  rw [Nat.sub_add_cancel V]
  exact E

theorem tag_exists (H : Feasible p (m+1) n z) (K : Together p m z (range (p^(m+1))))
    (X : u<p^m) (N : ¬long_pair p m z u) (L : y ≠ x)
    (Q : paint p m z u y=paint p m z u x) :
    ∃ w ∈ options m (paint p m z) u (paint p m z u x), tag m z u x y w := by
  have A : ¬(p:ℤ)^(m+m) ∣ z (slot p m u y)-z (slot p m u x) := fun D => N ⟨x,y,L,D⟩
  obtain ⟨j,J,E⟩ := Torus.Chain.order_below A
  have B := slot_exact (m:=m) (x:=u) L
  have M := equal_tint (H.lip B.1) Q
  have D : m+1 ≤ j := by
    by_contra! R
    exact E.2 ((pow_dvd_pow _ R).trans M)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show m≤j by omega)
  let f := fun i : F => tint p (m+d) z (slot p m u i)
  let r := slope f x y
  have R : r ≠ 0 := by
    apply div_ne_zero _ (sub_ne_zero.mpr L)
    exact sub_ne_zero.mpr (fun C => E.2 (equal_tint E.1 C))
  have U : Full p m d z r (slot p m u x) (slot p m u y) := by
    refine ⟨B,tint_match (U:=(y.val:ℤ)-x.val) E.1 ?_ ?_⟩
    · simp [slot];ring
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact (div_eq_iff (sub_ne_zero.mpr L)).mp rfl
  exact ⟨_,full_option H K X U R (by omega) (by omega),d,by omega,by omega,rfl,E,U,rfl⟩

theorem tag_unique (H : Feasible p (m+1) n z) (X : u<p^m)
    (T : tag m z u x y w) (W : tag m z u x i w) (L : w.2≠0) : y=i := by
  obtain ⟨d,_,D,E,_,A,_⟩ := T
  obtain ⟨e,_,Fe,K,_,B,_⟩ := W
  have R : e=d := by omega
  subst e
  by_contra N
  exact A.alone H (slot_lt X _) (slot_lt X _) (slot_lt X _)
    ((slot_inj (prime p).pos _ _).ne (Ne.symm N)) (.inl L) ⟨m,by omega,B.1,B.2⟩

#print axioms tag_exists
end
end Torus.Chain.Canopy.Tangent
