import TorusFiveFairBranch
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

variable {F:Board a b t} {T:Finset (Fin t)}

def dig (p m:ℕ) (v:ℤ) : ZMod p := ↑(v/m)

theorem advance {i j:ℤ} (h:i ≡ j [ZMOD m]) (e:dig p m i = dig p m j) :
    i ≡ j [ZMOD (↑(m*p:ℕ):ℤ)] := by
  have d := Int.emod_add_mul_ediv i m
  have f := Int.emod_add_mul_ediv j m
  unfold Int.ModEq at h
  rw [h] at d
  rw [Nat.cast_mul]
  have H := ((ZMod.intCast_eq_intCast_iff _ _ _).mp e).mul_left' (c:=(m:ℤ)) |>.add_left (j % m)
  rwa [d,f] at H

theorem child (hs:F.holds x T (3^k)) (big:3≤T.card) (lt:k<b) (z:ZMod 3) :
    F.holds x (T.filter fun i => F.next x (3^k) i = z) (3^(k+1)) := by
  intro i hi u j hj v
  obtain ⟨h,e⟩ := mem_filter.mp hi
  obtain ⟨h',e'⟩ := mem_filter.mp hj
  rw [pow_succ]
  exact advance (hs i h u j h' v)
    (((one_more hs big lt i h u).trans e).trans ((one_more hs big lt j h' v).trans e').symm)

open Classical in
noncomputable def Board.solids (F:Board a b t) (x:ZMod 2) (T:Finset (Fin t)) :=
  T.filter (fun i => F.Solid (i,x))

theorem solid_count (hs:F.holds x T (3^k)) (n:ℕ) (hn:k+n=b) :
    3*T.card ≤ 2*3^n + (F.solids x T).card := by
  classical
  induction n generalizing k T with
  | zero =>
    have e:k=b := by omega
    rw [e] at hs
    have H : F.solids x T=T := by
      apply filter_eq_self.mpr
      intro i hi u
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hs i hi u i hi 0)
    have := leaf hs
    rw [H,pow_zero]
    omega
  | succ n ih =>
    by_cases sm:T.card ≤ 2
    · have h : 0<3^n := by positivity
      rw [pow_succ];omega
    let D := F.next x (3^k)
    have sum := sum_le_sum (s:=univ) (fun z (_:z ∈ (univ:Finset (ZMod 3))) =>
      ih (child hs (by omega) (by omega) z) (by omega))
    have R : ∑ z:ZMod 3, (T.filter fun i => D i=z).card = T.card := by
      simpa using sum_card_fiberwise_eq_card_filter T univ D
    have W : ∑ z:ZMod 3, (F.solids x (T.filter fun i => D i=z)).card =
        (F.solids x T).card := by
      simpa only [Board.solids,filter_filter,mem_univ,and_true, true_and, and_comm] using
        sum_card_fiberwise_eq_card_filter (F.solids x T) univ D
    rw [←mul_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at sum
    unfold D at W R
    rw [R,W] at sum
    rw [pow_succ];omega

theorem solid_floor (F:Board a b t) (x:ZMod 2) :
    3*t ≤ 2*3^b+(F.solids x univ).card := by
  have h : F.holds x univ (3^0) := by
    intro i _ u j _ v
    simp [Int.ModEq]
  simpa using solid_count h b (by omega)

#print axioms solid_floor
end Torus.Duplex.Fair
