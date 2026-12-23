import TorusFiveArborScreenPoll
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

namespace View

namespace Screen
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {u₀ v₀:ℕ→ℤ} {c:ℕ→ℕ}

theorem sampled (H:Feasible p (a+1+k) n z)
    (Q:∀i<p^(a+1),∃u<p^(a+1+k),i≡u [MOD p^(a+1)] ∧ w i=z u)
    (U:Enough p (a+1) k z w (demand p a d w)):Test p a d w:=
  Prune.obstruction H Q U

theorem counted (H:Feasible p (a+1+k) n z)
    (V:Tally p a k d z (pick p a k d z)):Test p a d (pick p a k d z):=
  sampled H (fun _ X=>(chosen X).1) V.enough

theorem selected (D:0<d) (H:Feasible p (a+1+k) n z)
    (V:Tally p a k d z (pick p a k d z)):
    let u:=pick p a k d z
    (∃w,Low p a d u w ∧ Trace p a d u w ∧ Feasible p (a+1) (a+1+(d+1)) w ∧
      Short p (a+1) (d+1) w) ↔ Apart p a d u ∧ ∀x<p^(a+1),∃F,Digit.Board p a d u x F:=by
  dsimp only
  rw [criterion D (counted H V) (picked _ _ _ H.lip),Digit.ready_iff]

theorem exact (D:0<d) (H:Feasible 3 (a+1+k) n z):
    Pass 3 a k d z ↔ ∃w,Tally 3 a k d z w ∧ Possible 3 a d w:=by
  constructor
  · rintro ⟨V,A⟩
    exact ⟨_,V,(exact_three D (counted H V) (picked _ _ _ H.lip)).mpr A⟩
  rintro ⟨w,V,K⟩
  exact (canonical D).mpr ⟨w,V,(signal K).1,(signal K).2.1,K.single⟩

theorem block (odd:2<p) (D:0<d) (H:Feasible p (a+1+k) n z) (P:Pass p a k d z):
    Block p (a+1) (a+1+(d+1)):=by
  obtain ⟨V,B,Q,C⟩:=P
  obtain ⟨w,_,F,K⟩:=possible odd D (counted H V) (picked _ _ _ H.lip) B Q C
  exact ⟨d,rfl,w,F,K⟩

theorem repeat_bound (odd:2<p) (D:0<d) (H:Feasible p (a+1+k) n z) (P:Pass p a k d z)
    (R:0<r) (t:ℕ):heightIndex p (t*(a+1)+r)≤t*(a+1+(d+1))+heightIndex p r:=by
  obtain ⟨_,F,_,L⟩:=(block_iff (d:=d)).mp (block odd D H P)
  rw [←Nat.add_assoc (a+1)]
  exact from_missing F L R t

theorem at729 (H:Feasible 3 6 14 z) (P:Pass 3 4 1 6 z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨_,V,_,T⟩:=(block_iff (d:=6)).mp (block (by decide) (by decide) H P)
  exact shorter729 V T

end Screen

end View

end Switch

end Torus.Compression.Repair.Prune
