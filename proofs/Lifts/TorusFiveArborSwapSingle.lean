import TorusFiveArborSwapLaw
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

def Single (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),x≠y → Bundle p a d z x y →
    ∀S T:ℤ,Outer p a d z x S → Outer p a d z x T → S≡T [ZMOD (p:ℤ)]

theorem Single.can (A:Single p a d z) (B:Apart p a d z):Can p a d z:=by
  intro i X j Y V
  by_cases L:∃S,Outer p a d z i S
  · obtain ⟨S,P⟩:=L
    have H:Locks p a d z i S:=fun R T=>A _ X _ Y V.1 V.bundle R S T P
    exact ⟨S,P.nz B X,H,fun _ T=>H _ (V.bundle.transfer T)⟩
  have K:Locks p a d z i 1:=fun R T=>(L ⟨R,T⟩).elim
  exact ⟨1,by exact_mod_cast (prime p).not_dvd_one,K,fun _ T=>K _ (V.bundle.transfer T)⟩

theorem Possible.single (K:Possible 3 a d z):Single 3 a d z:=by
  obtain ⟨w,P,H,T⟩:=K
  intro i X j Y I V R S U F
  obtain ⟨_,_,G,_⟩:=lock P H T X Y I V
  exact (G R U).trans (G S F).symm

theorem law (D:0<d) (H:Feasible 3 (a+1) (a+1+(d+1)) z):
    Possible 3 a d z ↔ Apart 3 a d z ∧ Small 3 a d z ∧ Single 3 a d z:=by
  refine ⟨fun K=>⟨(signal K).1,(signal K).2.1,K.single⟩,?_⟩
  rintro ⟨B,Q,A⟩
  exact (classify D H).mpr ⟨B,Q,A.can B⟩

variable {q:ZMod p}

omit [Fact p.Prime] in
theorem bundle_tilt (q:ZMod p) (V:Bundle p a d z x y):
    Bundle p a d (translate p d q z) x y:=by
  refine ⟨V.1,?_⟩
  rw [Int.modEq_iff_dvd,translate,translate,sub_sub_sub_comm,←mul_sub]
  exact Int.modEq_iff_dvd.mp (V.meet q.val).symm

omit [Fact p.Prime] in
theorem bundle_back (V:Bundle p a d (translate p d q z) x y):
    Bundle p a d z x y:=by
  apply pins (S:=q.val) V.1
  have G:=Int.modEq_iff_dvd.mp V.2
  rw [translate,translate,sub_sub_sub_comm,←mul_sub] at G
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr G)

omit [Fact p.Prime] in
theorem outer_tilt (q:ZMod p) (A:Outer p a d z x R):Outer p a d (translate p d q z) x (R-q.val):=by
  obtain ⟨y,Y,N,F⟩:=A
  refine ⟨y,Y,N,?_⟩
  rw [Meet,translate,translate,sub_sub_sub_comm,←mul_sub,mul_sub ((p:ℤ)^d) R,sub_mul]
  exact Int.ModEq.sub F (Int.ModEq.refl _)

omit [Fact p.Prime] in
theorem outer_back (A:Outer p a d (translate p d q z) x R):Outer p a d z x (R+q.val):=by
  obtain ⟨y,Y,N,F⟩:=A
  refine ⟨y,Y,N,?_⟩
  rw [Meet,translate,translate,sub_sub_sub_comm,←mul_sub] at F
  rw [Meet,mul_add,add_mul]
  have V:=F.add (Int.ModEq.refl ((p:ℤ)^d*q.val*((y:ℤ)-x)))
  rwa [sub_add_cancel] at V

end Switch

end Torus.Compression.Repair.Prune
