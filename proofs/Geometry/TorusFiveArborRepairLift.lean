import TorusFiveArborRepairEvents
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

open Torus.Branch
variable {Y₀:ι→ℤ}

structure Realizes (s p b:ℕ) (g:ι→Point) (x:ι→ZMod p) (Y:ι→ℤ):Prop where
  oldY:∀i,Y i≡(g i).2 [ZMOD (s*p^b:ℕ)]
  newY:∀i,Y i≡(add p b (g i) (x i)).2 [ZMOD (p^(b+1):ℕ)]

omit [Fact p.Prime] in
theorem realize (co:(r*s).Coprime p) (b:ℕ) (g:ι→Point) (x:ι→ZMod p):
    ∃Y,Realizes s p b g x Y:=by
  have C:=(co.pow_right 1).mul_right (co.pow_right (b+1))
  choose f _ ψ _ ω using (fun i=>glue C (g i) (add p b (g i) (x i)))
  refine ⟨fun i=>(f i).2,?_,ω⟩
  intro i
  rw [Nat.cast_mul]
  have cp:s.Coprime (p^b):=(co.of_dvd_left (dvd_mul_left s r)).pow_right b
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using cp)).mp
  refine ⟨ψ i,((ω i).of_dvd (Int.ofNat_dvd.mpr (pow_dvd_pow _ (Nat.le_succ b)))).trans ?_⟩
  rw [Int.natCast_pow]
  exact old _ _

theorem digits (H:∀i,Y₀ i≡(g i).2 [ZMOD (s*p^b:ℕ)]):
    ∃x,Realizes s p b g x Y₀:=by
  have K (i:ι):(p:ℤ)^b ∣ Y₀ i-(g i).2:=by
    rw [←Int.natCast_pow]
    exact Int.modEq_iff_dvd.mp ((H i).symm.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left _ _)))
  choose t T using K
  refine ⟨fun i=>↑(t i),H,?_⟩
  intro i
  have B:t i≡((↑(t i):ZMod p).val:ℤ) [ZMOD p]:=by
    rw [←ZMod.intCast_eq_intCast_iff];simp
  rw [Int.natCast_pow,pow_succ]
  have V:(p:ℤ)^b*t i≡p^b*((↑(t i):ZMod p).val:ℤ) [ZMOD (p:ℤ)^b*p]:=B.mul_left'
  simpa only [add,←T i,add_sub_cancel] using V.add_left (g i).2

variable [Fintype ι]

omit [Fact p.Prime] in
theorem Realizes.cap (co:(r*s).Coprime p) (W:Realizes s p b g x Y₀):
    Cap (r*p^a) (s*p^(b+1)) (fun i=>((g i).1,Y₀ i)) ↔ Avoids (lines r s p a b g) x:=by
  have K (i:ι):Y₀ i≡(g i).2 [ZMOD s]:=
    (W.oldY i).of_dvd (Int.ofNat_dvd.mpr (dvd_mul_right _ _))
  have C:=(co.pow_right a).mul_right (co.pow_right (b+1))
  rw [avoidsLines]
  constructor
  · intro H i j l ij il jl P Q
    apply H _ _ _ ij il jl
    apply (Torus.split C _ _ _).mpr
    exact ⟨line_congr (A:=g i) (B:=g j) (C:=g l)
      (Int.ModEq.refl _) (K i).symm (Int.ModEq.refl _) (K j).symm
      (Int.ModEq.refl _) (K l).symm P,
      line_congr (A:=add p b (g i) (x i)) (B:=add p b (g j) (x j)) (C:=add p b (g l) (x l))
      (Int.ModEq.refl _) (W.newY i).symm (Int.ModEq.refl _) (W.newY j).symm
        (Int.ModEq.refl _) (W.newY l).symm Q⟩
  intro H i j l ij il jl L
  obtain ⟨P,Q⟩:=(Torus.split C _ _ _).mp L
  exact H _ _ _ ij il jl (line_congr (A:=((g i).1,Y₀ i)) (B:=((g j).1,Y₀ j)) (C:=((g l).1,Y₀ l))
      (Int.ModEq.refl _) (K i) (Int.ModEq.refl _) (K j)
      (Int.ModEq.refl _) (K l) P)
    (line_congr (A:=((g i).1,Y₀ i)) (B:=((g j).1,Y₀ j)) (C:=((g l).1,Y₀ l))
      (Int.ModEq.refl _) (W.newY i) (Int.ModEq.refl _) (W.newY j)
      (Int.ModEq.refl _) (W.newY l) Q)

#print axioms Realizes.cap

end Repair

end Torus.Compression
