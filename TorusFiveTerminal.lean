import TorusFiveRange

/-! A five-point row at the final level must use every direction. -/
namespace Torus.Five.Profile
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

structure Terminal (T : Data) where
  idx : K → I
  W : K → ℤ
  dx : ∀ i j, ((idx j).val:ℤ)-(idx i).val = 25*(rep j-rep i)
  dy : ∀ i j, ((T (idx j)).val:ℤ)-(T (idx i)).val = 5^5*(W j-W i)

namespace Terminal
variable (G : Terminal T)

def tilt (s i : K) := (G.W i:K)-s*i

theorem inj : Function.Injective G.idx := by
  intro i j e
  have E := G.dx i j
  rw [e] at E
  have eq : rep i=rep j := by omega
  simpa only [cast_rep] using congrArg (fun w : ℤ => (w:K)) eq

theorem hit {s v i j : K} {t : I} (p : (t.val:K) = s+v)
    (e : G.tilt s j-G.tilt s i = v*(j-i)) :
    fits 5 3 3 t.val (((G.idx j).val:ℤ)-(G.idx i).val)
      (((T (G.idx j)).val:ℤ)-(T (G.idx i)).val) := by
  have m : G.W j-G.W i ≡ (t.val:ℤ)*(rep j-rep i) [ZMOD ((5:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
      cast_rep,cast_rep,p]
    unfold tilt at e
    linear_combination e
  rw [fits,G.dx,G.dy]
  norm_num only [Nat.cast_ofNat]
  rw [show (125:ℤ)*t.val*(25*(rep j-rep i)) = 3125*((t.val:ℤ)*(rep j-rep i)) by ring]
  exact Int.ModEq.mul_left' m

theorem clean (ht : Valid T) (s : K) : Clean (G.tilt s) := by
  intro k x y hx hy e
  have xk : x ≠ k := fun he => hx (congrArg (G.tilt s) he)
  have yk : y ≠ k := fun he => hy (congrArg (G.tilt s) he)
  let v := (G.tilt s x-G.tilt s k)/(x-k)
  have vy : v = (G.tilt s y-G.tilt s k)/(y-k) :=
    (div_eq_div_iff (sub_ne_zero.mpr xk) (sub_ne_zero.mpr yk)).mpr e
  let t : I := ⟨(s+v).val,lt_of_lt_of_le (ZMod.val_lt _) (by decide : 5 ≤ 5^3)⟩
  have p : (t.val:K) = s+v := ZMod.natCast_zmod_val (s+v)
  by_contra xy
  apply ht.2 (G.idx k) (G.idx x) (G.idx y) (G.inj.ne xk.symm)
    (G.inj.ne yk.symm) (G.inj.ne xy) ⟨3,by decide⟩ t (Or.inr rfl)
  · exact G.hit p (div_mul_cancel₀ _ (sub_ne_zero.mpr xk)).symm
  exact G.hit p (by rw [vy,div_mul_cancel₀ _ (sub_ne_zero.mpr yk)])

theorem no_outside (ht : Valid T) {s : K} (out : ∀ k, Outside T (G.idx k) 3 s) : False := by
  have inj : Function.Injective (G.tilt s) := by
    intro i j e
    by_contra ne
    obtain ⟨z,t,hz,he,hf⟩ := out i
    have iz : G.idx i ≠ z := by rintro rfl;exact hz (by simp)
    have jz : G.idx j ≠ z := by rintro rfl;exact hz ⟨_,G.dx i j⟩
    exact ht.2 (G.idx i) (G.idx j) z (G.inj.ne ne) iz jz ⟨3,by decide⟩ t (Or.inr rfl)
      (G.hit (s:=s) (v:=0) (by rwa [add_zero]) (by rw [e,sub_self,zero_mul])) hf
  have bound := (G.clean ht s).range
  rw [card_image_of_injective _ inj,card_univ,ZMod.card] at bound
  omega

#print axioms no_outside
end Terminal
end Torus.Five.Profile
