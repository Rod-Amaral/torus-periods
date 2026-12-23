import TorusFiveArborPool729
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

namespace Lift
open Torus.Chain Torus.Compression.Pivot Torus.Compression.Pivot.Majority.Rays.Fan
variable {F₀ G:ι→ℤ} {I:Finset ι} {U₀ V₀ W₀:ℤ} {x₀ y₀ z₀:ℕ}

open Offset.Pool Offset.Pool.Full Offset.Pool.Full.Threshold Offset.Pool.Full.Threshold.Example

theorem on_section (H:Cap (p^(a+k)) (p^n) (fun i:I=>F i.val))
    (A:0<a) (S:∀i∈I,(F i).1≡F₀ i [ZMOD (p:ℤ)^a] ∧
      (F i).2≡(p:ℤ)^d*F₀ i [ZMOD (p:ℤ)^(a+d)]):
    Fits p k (a-1) I F₀:=by
  let B:Point:=(0,0)
  let C:Point:=(1,(p:ℤ)^d)
  have R:Exact p d (C.2-B.2):=by
    simp only [C,B,sub_zero]
    refine ⟨dvd_refl _,?_⟩
    rw [pow_succ]
    intro U
    have V:= (Int.mul_dvd_mul_iff_left (pow_ne_zero d
      (Int.natCast_ne_zero.mpr (prime p).ne_zero)) (a:=(p:ℤ)^d)
      (b:=(p:ℤ)) (c:=1)).mp (by simpa using U)
    exact (Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one V
  have P (i:ι) (V:i∈I):Offset.Site p a (a-1) n B C (F i) (F₀ i):=by
    apply Offset.site (d:=d) (C:=F i) ⟨0,A,by simp,by simpa using R.2⟩ R (by omega)
    · simpa [B,C] using (S _ V).1
    · simpa [B,C,mul_comm] using (S _ V).2
    exact ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩
  have W (i:ι):∃x y:ℤ,i∈I → Coord p a n B C (F i) x y ∧
      x≡F₀ i [ZMOD (p:ℤ)^(a-1+1)]:=by
    by_cases V:i∈I
    · obtain ⟨x,y,Q⟩:=P _ V
      exact ⟨x,y,fun _=>Q⟩
    exact ⟨0,0,fun Y=>False.elim (V Y)⟩
  choose x y Q using W
  refine ⟨x,y,?_,fun i X=>(Q i X).2⟩
  intro i X j Y l Z ij il jl t c B₁ B₂ B₃
  apply H ⟨i,X⟩ ⟨j,Y⟩ ⟨l,Z⟩ (fun V=>ij (congrArg Subtype.val V))
    (fun V=>il (congrArg Subtype.val V)) (fun V=>jl (congrArg Subtype.val V))
  exact combine (fun _ T=>(Q _ T).1) X Y Z B₁ B₂ B₃

theorem cutoff (K:2≤k) (A:0<a) (Q:SharpCap p k a d n s):
    s+boundary p k≤2*p^k+2:=by
  obtain ⟨E,F,rfl,X,Y,H,_,S,R⟩:=Q
  by_contra! L
  have T:¬addr (0,0)≡addr (1,1) [ZMOD p]:=by
    simp only [addr,Nat.cast_zero,Nat.cast_one,Int.modEq_iff_dvd,sub_zero]
    exact (Nat.prime_iff_prime_int.mp (prime p)).not_dvd_one
  have W:=(criterion K L X Y T).mp (on_section H A S)
  exact R (by simpa [addr] using W)

theorem maximum729 :
    IsGreatest {s:ℕ | SharpCap 3 2 4 5 14 s} 14:=by
  refine ⟨at729,fun _ H=>?_⟩
  have Q:=cutoff le_rfl (by decide) H
  norm_num [boundary] at Q
  omega

#print axioms cutoff
#print axioms maximum729

end Lift

end SectionLine

end Torus.Compression
