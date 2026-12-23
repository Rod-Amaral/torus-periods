import TorusFiveArborWordCode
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

namespace Build
variable {x y z:ℤ×ℕ} {a₁ a₂ a₃:ℕ} {v₁ v₂:ℤ}

def band (r:ℤ) (a:ℕ):Finset (ℤ×ℕ):=(range a).image (Prod.mk r)

def pile (a b c:ℕ):Finset (ℤ×ℕ):=band (-1) a ∪ (band 0 b ∪ band 1 c)

def label (p k d:ℕ) (W:ℤ) (x:ℤ×ℕ):ℤ:=
  if x.1=0 then W*(-1-code p k d x.2) else (code p k d x.2:ℤ)

def goal (u t c:ℤ):ℤ:=if u=0 then -1-2*c else t*u+c

theorem mem_band:x∈band v₁ a ↔ x.1=v₁ ∧ x.2<a:=by
  rcases x with ⟨u,i⟩
  simp [band,eq_comm,and_comm]

theorem count (u:ℤ) (a:ℕ):(band u a).card=a:=by
  rw [band,card_image_of_injective _ (fun _ _ T=>congrArg Prod.snd T),card_range]

theorem mem_pile:x∈pile a b k ↔
    (x.1= -1∧x.2<a) ∨ (x.1=0∧x.2<b) ∨ (x.1=1∧x.2<k):=by simp [pile,mem_band]

omit [Fact p.Prime] in
theorem hit (W₂:(2:ℤ)*W≡1 [ZMOD (p:ℤ)^k])
    (H:On p k Prod.fst (label p k d W) x t₀ c₀):
    (code p k d x.2:ℤ)≡goal x.1 t₀ c₀ [ZMOD (p:ℤ)^k]:=by
  by_cases K:x.1=0
  · have V:W*(-1-code p k d x.2)≡c₀ [ZMOD (p:ℤ)^k]:=by
      simpa only [On,label,K,ite_true,mul_zero,zero_add] using H
    have I:=(V.mul_left 2)
    rw [←mul_assoc] at I
    have Q:=(W₂.symm.mul_right (-1-code p k d x.2)).trans I
    rw [one_mul] at Q
    rw [goal,ite_eq_left K]
    convert Q.neg.add_left (-1) using 1 <;>ring
  simpa only [On,label,goal,ite_eq_right K] using H

theorem separate (D:d<k) (W₂:(2:ℤ)*W≡1 [ZMOD (p:ℤ)^k])
    (X:x.2<p^k) (Y:y.2<p^k)
    (V:On p k Prod.fst (label p k d W) x t₀ c₀)
    (U:On p k Prod.fst (label p k d W) y t₀ c₀)
    (J:x≠y):x.1≠y.1:=by
  intro L
  have K:=hit W₂ V
  rw [L] at K
  exact J (Prod.ext L (code_inj D.le X Y (K.trans (hit W₂ U).symm)))

theorem clear (D:d<k) (W₂:(2:ℤ)*W≡1 [ZMOD (p:ℤ)^k])
    (H:(a₁-1)/p^d+(a₂-1)/p^d+(a₃-1)/p^d+2≤p^(k-d))
    (A:a₁≤p^k) (B:a₂≤p^k) (C:a₃≤p^k):
    Clear p k Prod.fst (label p k d W) (pile a₁ a₂ a₃):=by
  intro x X y Y z Z xy xz yz t c V U R
  rw [mem_pile] at X Y Z
  have E:x.1≠y.1:=separate D W₂ (by omega) (by omega) V U xy
  have F:x.1≠z.1:=separate D W₂ (by omega) (by omega) V R xz
  have G:y.1≠z.1:=separate D W₂ (by omega) (by omega) U R yz
  have P (u:ℤ) (n:ℕ) (Q:(u= -1 ∧ n=a₁) ∨ (u=0 ∧ n=a₂) ∨ (u=1 ∧ n=a₃)):
      ∃i<n,(code p k d i:ℤ)≡goal u t c [ZMOD (p:ℤ)^k]:=by
    have L:x.1=u ∨ y.1=u ∨ z.1=u:=by omega
    rcases L with rfl|rfl|rfl
    · exact ⟨x.2,by omega,hit W₂ V⟩
    · exact ⟨y.2,by omega,hit W₂ U⟩
    exact ⟨z.2,by omega,hit W₂ R⟩
  obtain ⟨i,I,M⟩:=P (-1) a₁ (by simp)
  obtain ⟨j,J,N⟩:=P 0 a₂ (by simp)
  obtain ⟨l,L,T⟩:=P 1 a₃ (by simp)
  apply code_no D H I J L
  convert (M.add N).add T using 1
  simp [goal]
  ring

#print axioms clear

end Build

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
