import TorusFiveArborOrbitRaySlice
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

def difference (n:ℕ) (W X₀:Pt→K) (A B:K[X]) (u:Pt):K:=
   binary n W X₀ A u - binary (n+1) W X₀ B u

theorem difference_calc (N:A.natDegree≤n) (D:B.natDegree≤n+1) (V:W u≠0):
    difference n W X₀ A B u=0 ↔
      B.eval (coord W X₀ u).1=A.eval (coord W X₀ u).1 * (coord W X₀ u).2:=by
  rw [difference,sub_eq_zero,binary_eval V N,binary_eval V D,pow_succ',←mul_assoc,
    mul_left_inj' (pow_ne_zero n V),coord]
  dsimp only
  rw [←div_eq_mul_inv,eq_div_iff V]
  exact eq_comm

theorem Viewpoint.difference_nonzero (P:Viewpoint S O W X₀) (N:A.natDegree≤n)
    (D:B.natDegree≤n+1) (Z:A≠0) (U:n<p) (V:2<p):
    difference n W X₀ A B≠0:=by
  intro L
  have E (t z:K) (Q:z≠0):B.eval t=A.eval t*z:=by
    obtain ⟨x,J,R⟩:=P.surj (t,z) Q
    have H:=(difference_calc (X₀:=X₀) N D J).mp (congrFun L x)
    rwa [R] at H
  have two:(2:K)≠0:=by
    have H:¬p∣2:=fun L=>V.not_ge (Nat.le_of_dvd (by decide) L)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp H
  apply Z
  apply eq_of_natDegree_lt_card_of_eval_eq A 0 (Function.injective_id (α:=K))
  · intro t
    rw [eval_zero,id_eq]
    linear_combination E t 1 one_ne_zero - E t 2 two
  rw [ZMod.card,natDegree_zero,max_eq_left (Nat.zero_le _)]
  omega

def budget (d:ℕ):=(4*d+1)^2+2*d*((d+1)^2)

theorem fee {L m n:ℕ} (H:n≤2*d) (R:s≤n) (W:budget d+L<m):
    (n-s+s+d)*(s+d)+L+s*(d*d)<m:=by
  have V:=Nat.mul_le_mul (show n-s+s+d≤4*d+1 by omega) (show s+d≤4*d+1 by omega)
  have J:=Nat.mul_le_mul (show s≤2*d by omega)
    (Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ d))
  simp only [Nat.succ_eq_add_one] at J
  unfold budget at W
  rw [pow_two,pow_two] at W
  exact Nat.lt_of_le_of_lt (by
    calc
      _ = (n-s+s+d)*(s+d)+s*(d*d)+L := by omega
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add V J) L) W

theorem reduce (P:Viewpoint S O W X₀) (G:Slice n W X₀ F s g) (A:Arc S) (T:Tangents S d)
    (H:n≤2*d) (M:2*d<p) (D:0<d) (Y:0<s) {V:Finset (XY p)} {L:ℕ}
    (E:V⊆S.erase O) (R:∀u∈V,F u=0) (size:budget d+L<V.card):
    ∃Z:Pt→K, Shape (n-s+1) Z ∧ Z≠0 ∧ L<(S.filter fun i=>Z i=0).card:=by
  have LE:=G.le
  have small:2<p:=by omega
  have I₁:Nonempty ↥V:=by
    obtain ⟨u,U₁⟩:=card_pos.mp (show 0<V.card by omega)
    exact ⟨⟨u,U₁⟩⟩
  let U:↥V→Pt:=Subtype.val
  have V₁ (i:↥V):U i∈S.erase O:=E i.property
  obtain ⟨B⟩:=P.graph A T D V₁ Subtype.val_injective
  have C:=B.cost small (by omega) Y (by omega)
    (fee H LE (L:=L) (by rwa [Fintype.card_coe])) (G.size s)
    (g:=fun j=> -g j) (by
      intro j J
      simp only [natDegree_neg]
      exact (G.size j).trans (by omega))
    (fun i=>G.equation (P.hz _ (V₁ i)) (R _ i.property))
  obtain ⟨B₁,Q,Q₁⟩:=C
  refine ⟨difference (n-s) W X₀ (g s) B₁,
    (P.binary_shape _ _).raise.sub (P.binary_shape _ _),
    P.difference_nonzero (G.size s) Q G.nz (by omega) small,Q₁.trans_le ?_⟩
  apply card_le_card_of_injOn U
  · intro i E₁
    exact mem_filter.mpr ⟨(mem_erase.mp (V₁ i)).2,
      (difference_calc (G.size s) Q (P.hz _ (V₁ i))).mpr (mem_filter.mp E₁).2⟩
  exact Subtype.val_injective.injOn

end
end Torus.OrbitRay
