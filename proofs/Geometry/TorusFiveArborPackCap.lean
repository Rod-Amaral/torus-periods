import TorusFiveArborPackBudget
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

def Recode (r s p a b D:ℕ) (g:ι→Point):Prop:=
  ∃W:ι→ℤ, (∀i,W i≡(g i).2 [ZMOD (s*p^b:ℕ)]) ∧
    Cap (r*p^a) (s*p^(a+D)) (fun i=>((g i).1,W i)) ∧
    Separated p a D (fun i=>((g i).1,W i))

variable [Fintype ι]

omit [Fact p.Prime] in
theorem realizeLift (hb:b≤a+D) (co:(r*s).Coprime p)
    (H:Cap (r*p^a) (s*p^b) g):
    (∃Y,Same p b univ (fun i=>(g i).2) Y ∧ Labels p a D univ (fun i=>(g i).1) Y) ↔
      Recode r s p a b D g:=by
  constructor
  · rintro ⟨Y,T,L⟩
    have C:=(co.pow_right a).mul_right (co.pow_right (a+D))
    choose f _ ψ _ ω using (fun i=>glue C (g i) ((g i).1,Y i))
    have R (i:ι):(f i).2≡(g i).2 [ZMOD (s*p^b:ℕ)]:=by
      rw [Nat.cast_mul]
      have cp:s.Coprime (p^b):=(co.of_dvd_left (dvd_mul_left s r)).pow_right b
      apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using cp)).mp
      exact ⟨ψ i,((ω i).of_dvd (Int.ofNat_dvd.mpr
        (pow_dvd_pow _ hb))).trans (T i (mem_univ i)).symm⟩
    refine ⟨fun i=>(f i).2,R,?_,?_⟩
    · intro i j l ij il jl A
      have N:((s*p^b:ℕ):ℤ) ∣ (s*p^(a+D):ℕ):=Int.ofNat_dvd.mpr
        (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hb))
      obtain ⟨u,v,x,y,P,Q,U,V⟩:=A
      apply H _ _ _ ij il jl
      exact line_congr (A:=((g i).1,(f i).2)) (B:=((g j).1,(f j).2)) (C:=((g l).1,(f l).2))
        (Int.ModEq.refl _) (R i) (Int.ModEq.refl _) (R j) (Int.ModEq.refl _) (R l)
        ⟨u,v,x,y,P,Q.of_dvd N,U,V.of_dvd N⟩
    intro i j ij
    have B (i:ι):Y i≡(f i).2 [ZMOD (p:ℤ)^(a+D)]:=by
      rw [←Int.natCast_pow]
      exact (ω i).symm
    have A:=L i (mem_univ i) j (mem_univ j) ij
    have M:=A.change (C:=((g j).1,(f j).2)) (Int.ModEq.refl _) (B j)
    exact (M.symm.change (C:=((g i).1,(f i).2)) (Int.ModEq.refl _) (B i)).symm
  rintro ⟨W,R,_,S⟩
  exact ⟨W,fun i _=>(R i).symm.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left _ _)),
    fun i _ j _ ij=>S i j ij⟩

theorem materialize (ha:0<a) (co:(r*s).Coprime p)
    (H:Cap (r*p^a) (s*p^b) g):
    Budget p a b d univ (fun i=>(g i).1) (fun i=>(g i).2) ↔
      Recode r s p a b (b+d) g:=
  (budget_iff ha).trans (realizeLift (by omega) co H)

#print axioms realizeLift
#print axioms materialize

end Packing

end Torus.Compression
