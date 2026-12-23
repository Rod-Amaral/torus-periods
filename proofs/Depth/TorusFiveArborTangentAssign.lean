import TorusFiveArborTangentTagPair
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

def deals (m : ℕ) (z : ℕ → ℤ) (u : ℕ) (U : Finset F) (W : Finset (ℕ × F)) :=
  ∀ x ∈ U, ∃ l : F → (ℕ × F), Set.InjOn l ↑(U.erase x) ∧
       ∀ y ∈ U.erase x, l y ∈ W ∧ tag m z u x y (l y)

theorem deals.bound (D : deals m z u U W) : U.card ≤ W.card+1 := by
  rcases U.eq_empty_or_nonempty with E|⟨x,X⟩
  · simp [E]
  obtain ⟨l,L,H⟩ := D _ X
  have K : (U.erase x).card ≤ W.card :=
    card_le_card_of_injOn l (fun y Y => (H y Y).1) L
  rw [card_erase_of_mem X] at K
  omega

theorem deals.saturated (D : deals m z u U W) (B : W.card < U.card) (X : x ∈ U) :
    ∃ l : F → (ℕ × F), Set.InjOn l ↑(U.erase x) ∧
       (U.erase x).image l = W ∧ ∀ y ∈ U.erase x, tag m z u x y (l y) := by
  obtain ⟨l,L,H⟩ := D _ X
  refine ⟨l,L,eq_of_subset_of_card_le ?_ ?_,fun y Y => (H y Y).2⟩
  · intro w E
    obtain ⟨y,Y,rfl⟩ := mem_image.mp E
    exact (H y Y).1
  rw [card_image_of_injOn L,card_erase_of_mem X]
  omega

def digit (p m j : ℕ) [Fact p.Prime] (z : ℕ → ℤ) (u : ℕ) (x : ZMod p) :=
  tint p (m+(m-j)) z (slot p m u x)

def decode (j : ℕ) (w : ℕ × F) := if w.1=j then w.2 else 0

theorem tag.read (E : tag m z u x y w) (L : w.1 ≤ j) :
    slope (digit p m j z u) x y = decode j w := by
  obtain ⟨d,D,M,Q,A,_,B⟩ := E
  rcases L.eq_or_lt with rfl|K
  · rw [decode,ite_eq_left rfl]
    unfold digit
    rw [Q,Nat.sub_sub_self M.le]
    exact B
  have Z : (p:ℤ)^(m+(m-j)+1) ∣ z (slot p m u y) - z (slot p m u x) :=
    (pow_dvd_pow _ (by omega:m+(m-j)+1≤m+d)).trans A.1
  rw [decode,ite_eq_right K.ne,slope,digit,digit]
  obtain ⟨v,V,T⟩ := tint_diff ((pow_dvd_pow _ (Nat.le_succ _)).trans Z)
  rw [V,pow_succ] at Z
  have I := Int.dvd_of_mul_dvd_mul_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)) Z
  rw [←T,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr I,zero_div]

theorem deals.strong (D : deals m z u U W) (A : 3≤U.card)
    (N : ∀ w ∈ W, w.2 ≠ 0) : U.card ≤ W.card := by
  by_contra! B
  have V := D.bound
  obtain ⟨w,W₀,J⟩ := exists_max_image W Prod.fst (card_pos.mp (by omega))
  let f := digit p m w.1 z u
  have value (x) (X : x∈U) : gradient U f x = ∑ v ∈ W, decode w.1 v := by
    obtain ⟨l,L,E,H⟩ := D.saturated B X
    rw [gradient,←E,sum_image L]
    apply sum_congr rfl
    intro y Y
    exact (H y Y).read (J _ (E ▸ mem_image_of_mem l Y))
  obtain ⟨i,I⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨l,L,E,H⟩ := D.saturated B I
  obtain ⟨x,X,R⟩ := mem_image.mp (show w ∈ (U.erase i).image l by rw [E];exact W₀)
  have Z : slope f i x = w.2 := by
    have T := H _ X
    rw [R] at T
    exact (T.read le_rfl).trans (ite_eq_left rfl)
  have C : U.erase i ⊆ {x} := by
    intro y Y
    have Q := equal_sums (fun a U b V => (value a U).trans (value b V).symm)
      I (mem_erase.mp X).2 (mem_erase.mp Y).2 (mem_erase.mp X).1 (mem_erase.mp Y).1
    have K := (H y Y).read (J _ (E ▸ mem_image_of_mem l Y))
    change slope f i y = _ at K
    rw [Q,Z,decode] at K
    split at K
    · rename_i P
      exact mem_singleton.mpr (L Y X ((Prod.ext P K.symm).trans R.symm))
    exact (N _ W₀ K).elim
  have G := card_le_card C
  rw [card_erase_of_mem I,card_singleton] at G
  omega

#print axioms deals.strong
end
end Torus.Chain.Canopy.Tangent
