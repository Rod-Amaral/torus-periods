import TorusFiveArborOrchardPredict
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

def Binary (a:ℕ) (f:ℕ→F) (A B:F):Prop:=∀x<3^a, f x=A ∨ f x=B

structure Small (a d q:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop where
  agree: PartialPrefix 3 (a+1) d z f A
  bound: ∀x<3^(a+1),f x=A → ∀r:F,r≠0 → load (a+1) d r z x≤q

theorem Binary.down (G:Binary (a+1) f A B) (i:F): Binary a (f ∘ put i) A B:=
  fun _ X=>G _ (put_lt i X)

theorem Binary.swap (G:Binary a f A B):Binary a f B A:=fun _ X=>(G _ X).symm

theorem Binary.total (G:Binary a f A B) (N:A≠B):
    groupSize 3 a f A+groupSize 3 a f B=3^a:=by
  have E:away 3 a f A=groupSize 3 a f B:=by
    unfold away groupSize
    congr 1
    apply filter_congr
    intro x X
    exact ⟨fun h=>(G x (mem_range.mp X)).resolve_left h,fun h L=>N (L.symm.trans h)⟩
  rw [←E]
  exact away_sum _ _ _ _

theorem reset (G:Binary (a+2) f A B) (N:A≠B) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) d z f) (sparse:∀l:F,l≠i → groupSize 3 (a+1) (f ∘ put l) A≤q):
    Small a d (q/3) (child z i) (f ∘ put i) A:=by
  constructor
  · intro x X U w Z V
    have Q:=(T.diff (put_lt i X) (put_lt i Z)).mp (U.trans V.symm)
    rw [dy H.lip,pow_succ'] at Q
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q
  intro x X U r R
  let l:=i+(B-A)/r
  have L:l≠i:=by simp [l,div_ne_zero (sub_ne_zero.mpr N.symm) R]
  have K:=T.count (i:=i) X U L (show B-A=r*(l-i) by
    simp only [l,add_sub_cancel_left]
    exact (mul_div_cancel₀ _ R).symm)
  have W:mass 3 (a+1) d z i x r l≤cross (a+1) d r z i x:=
    single_le_sum (f:=mass 3 (a+1) d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have Y:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip] at Y
  have :=sparse l L
  have :=(G.down l).total N
  omega

def Related (d:ℕ) (z:ℕ→ℤ) (x y:ℕ):Prop:=(3:ℤ)^(d+1)∣z y-z x

theorem Small.ratio (U:Small (a+1) d q z f A) (L:l≠i)
    (X:x<3^(a+1)) (Y:y<3^(a+1)) (I:f (put i x)=A) (J:f (put l y)=A)
    (W:¬Related d z (put i x) (put l y)):
    ∃r:F,r≠0 ∧ matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
  obtain ⟨b,K⟩:=U.agree _ (put_lt i X) I _ (put_lt l Y) J
  have Q:(b:F)≠0:=by
    intro Z
    apply W
    rw [Related,K,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp Z)
  refine ⟨(b:F)/(l-i),div_ne_zero Q (sub_ne_zero.mpr L),?_⟩
  rw [matchAt,K,show 0+1+d=d+1 by omega,mul_assoc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr L)).symm
end Torus.Pencil.Arbor.Depth.Duet
