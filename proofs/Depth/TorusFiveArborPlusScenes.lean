import TorusFiveArborPlusSlice
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "P" => ZMod p
variable {S:Finset (XY p)}

omit [Fact p.Prime] in
theorem in_stripe (C:r.Coprime q) (i:I) (x:ℕ) :
    i∈stripe f (x:ZMod (r*q)) ↔ i∈stripe f (x:ZMod r) ∧ i∈stripe f (x:ZMod q) := by
  let c:=ZMod.chineseRemainder C
  simp only [stripe,mem_part,mem_univ,true_and,base]
  rw [←c.injective.eq_iff,map_intCast,map_natCast]
  exact Prod.ext_iff

omit [Fact p.Prime] in
theorem view_eq (C:r.Coprime q) (x:ℕ) (z:ZMod r) (E:(x:ZMod r)=z):
    scene p (fun i:stripe f z=>f i) (x:ZMod q)=scene p f (x:ZMod (r*q)) := by
  subst z
  ext u
  simp only [scene,mem_image]
  constructor
  · rintro ⟨i,H,K⟩
    exact ⟨i.val,(in_stripe C i.val x).mpr ⟨i.2,mem_part.mpr ⟨mem_univ _,(mem_part.mp H).2⟩⟩,K⟩
  rintro ⟨i,H,K⟩
  obtain ⟨a,b⟩:=(in_stripe C i x).mp H
  exact ⟨⟨i,a⟩,mem_part.mpr ⟨mem_univ _,(mem_part.mp b).2⟩,K⟩

def Stays (T:ℕ→Prop) (r:ℕ) := ∀x y:ℕ,x≡y [MOD r] → T x → T y

theorem Multi.move [Fact q.Prime] [NeZero r] (h:Multi (r*q) (s*q^k) p d f)
    (C:(r*s).Coprime (q*q^k)) (lt:q<p) (wide:Wide q p d) (A:Anchor S) :
    Stays (fun x:ℕ=>scene p f (x:ZMod (r*q))⊆S) r := by
  intro x y e D
  have E := (ZMod.natCast_eq_natCast_iff x y r).mpr e
  have co:=C.of_dvd (dvd_mul_right r s) (dvd_mul_right q (q^k))
  rw [←view_eq co x (x:ZMod r) rfl] at D
  rw [←view_eq co y (x:ZMod r) E.symm]
  exact (h.subgrid C lt (x:ZMod r)).support wide A D _
end Torus.Near
