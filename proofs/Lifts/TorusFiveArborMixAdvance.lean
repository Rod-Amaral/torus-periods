import TorusFiveArborMixRefine
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

def Safe (m n:ℕ) (f g:F→F) (U R:F→Point) (S T:Finset F):Prop:=
  ∀x∈S,∀y∈S,x≠y → ∀v∈T,f v≠g v → det (x,f x) (y,f y) (v,g v)=0 →
    ¬Line m n (U x) (U y) (R v)

theorem advance (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (N:f≠g) (P:Enough p (c*(m*s)) l) (Q:q.Prime) (M:0<m*s)
    (G₁:q∣m*s) (A:Narrow m c U S) (B:p≤T.card+l) (D:Safe m (q^b*s) f g U R S T)
    (C:Cluster q j U S):Cluster q (j+1) R T:=by
  obtain ⟨V,Z,L,E⟩:=refine_block Q M A C
  obtain ⟨W,Y,G,F₀,F₁⟩:=part H K N P L B
  have P₁:=Tree.prime p |>.pos
  have X:V.Nonempty:=card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at L
    omega)
  obtain ⟨u,J⟩:=X
  have A₁ (v:F) (I:v∈W):(R v).2≡(U u).2 [ZMOD (q^(j+1):ℕ)]:=by
    obtain ⟨x,O,y,T₁,NE,F₂⟩:=F₁ v I
    have B₁:=force Q (E y T₁ x O).1 (E y T₁ x O).2 (D x (Z O) y (Z T₁) NE _ (Y I) (mem_regular.mp (F₀ I)) F₂)
    apply B₁.trans
    exact (E x O u J).2.of_dvd (Int.natCast_dvd_natCast.mpr (by rw [pow_succ];exact Nat.mul_dvd_mul_left _ G₁))
  exact ⟨W,Y,G,fun x I y T₁=>(A₁ x I).trans (A₁ y T₁).symm⟩

theorem terminal (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (N:f≠g) (P:Enough p (c*(m*s)) l) (Q:q.Prime) (M:0<m*s)
    (A:Narrow m c U S) (B:p≤T.card+l) (D:Safe m (q^b*s) f g U R S T)
    (C:Cluster q b U S):False:=by
  obtain ⟨V,Z,L,E⟩:=refine_block Q M A C
  obtain ⟨W,Y,G,F₀,F₁⟩:=part H K N P L B
  obtain ⟨v,I⟩:=card_pos.mp (show 0<W.card by have:=Tree.prime p |>.pos;omega)
  obtain ⟨x,O,y,T₁,NE,F₂⟩:=F₁ v I
  apply D x (Z O) y (Z T₁) NE _ (Y I) (mem_regular.mp (F₀ I)) F₂
  have R₁:(U y).2≡(U x).2 [ZMOD (q^b*s:ℕ)]:=
    (E y T₁ x O).2.of_dvd (Int.natCast_dvd_natCast.mpr
      (Nat.mul_dvd_mul_left _ (dvd_mul_left s m)))
  exact ⟨0,1,(R v).1-(U x).1,(R v).2-(U x).2,by simpa using (E y T₁ x O).1.sub_right (U x).1,by simpa using R₁.sub_right (U x).2,by simp,by simp⟩

#print axioms advance
#print axioms terminal

end
end Torus.Mirror.Spin.Mixing
