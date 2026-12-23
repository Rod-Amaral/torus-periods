import TorusFiveArborPoolSingle
import TorusFiveArborPackUpper
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

namespace Pool
variable {L:ι→ℤ} {T:Finset ι}

namespace Full
variable {F₁₁:ι→ℤ} {R₁:Finset ι}

def Safe (p k:ℕ) (I:Finset ι) (L G:ι→ℤ):Prop:=
  ∀i∈I,∀j∈I,i≠j → ∀t,¬Meet p k L G i j t

theorem Single.packing (A:Single p L I X):
    Packing.need p k I (drop p X L)≤1 ↔ ∃G,Safe p k I L G:=by
  rw [←Packing.packed_iff]
  constructor
  · rintro ⟨f,G,H,P⟩
    refine ⟨G,fun i B j C T=>(A.free B C).mp (P _ B _ C T ?_)⟩
    exact card_le_one.mp H _ (mem_image_of_mem f B) _ (mem_image_of_mem f C)
  rintro ⟨G,Q⟩
  refine ⟨fun _=>0,G,?_,fun i B j C T _=>(A.free B C).mpr (Q i B j C T)⟩
  exact card_le_one.mpr (by simp)

def head (p e:ℕ) (L:ι→ℤ) (i:ι):ℤ:=L i%(p:ℤ)^(e+1)

omit [Fact p.Prime] in
theorem head_eq (p e:ℕ) (L:ι→ℤ) (i:ι):head p e L i≡L i [ZMOD (p:ℤ)^(e+1)]:=by
  rw [Int.ModEq,head,Int.emod_emod]

omit [Fact p.Prime] in
theorem Single.take (A:Single p L I X) (e:ℕ):Single p (head p e L) I X:=
  fun _ T=>((head_eq _ _ _ _).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero e))).trans (A _ T)

theorem Safe.take (S:Safe p k I F₀ G) (U:∀i∈I,F₀ i≡L i [ZMOD (p:ℤ)^(e+1)]):
    Safe p k I (head p e L) G:=by
  intro i B j C T t M
  by_cases P:(p:ℤ)^(e+1)∣F₀ j-F₀ i
  · have V:head p e L j=head p e L i:=
      show L j≡L i [ZMOD (p:ℤ)^(e+1)] from
        ((U j C).symm.trans (Int.modEq_iff_dvd.mpr P).symm).trans (U i B)
    apply S i B j C T 0
    simpa only [Meet,V,sub_self,mul_zero,zero_mul] using M
  obtain ⟨h,H,R⟩:=order_below P
  have K (m:ι) (A:m∈I):head p e L m≡F₀ m [ZMOD (p:ℤ)^h]:=
    ((head_eq _ _ _ _).trans (U m A).symm).of_dvd (pow_dvd_pow _ H.le)
  have D:(p:ℤ)^h∣head p e L j-head p e L i:=
    ((K j C).sub (K i B)).dvd_iff.mpr R.1
  by_cases Q:h≤k
  · unfold Meet at M
    obtain ⟨s,V⟩:=ratio R ((M.of_dvd (pow_dvd_pow _ Q)).dvd_iff.mpr
      (dvd_mul_of_dvd_right D t)) k
    exact S i B j C T s V
  apply S i B j C T 0
  rw [Meet,zero_mul]
  exact Int.ModEq.trans M (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (le_of_not_ge Q)).trans D) t))

#print axioms Safe.take
#print axioms Single.packing

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
