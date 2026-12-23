import TorusFiveArborLayersSolve
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

open Crossing.Collapse

theorem spaced_repair (hp:p.Prime) (hq:q.Prime) (C:(p^a).Coprime (q^b))
    (W:Spaced (p^a) (q^b) p (h+1) f f V)
    (H:Bell.Fits (p^a*q^b) k f V) (J:p^a*q^b*k≤V.card+d)
    (R:h<a) (L:d<p^(a-h)):FullCount (p^a*q^b) k f V:=by
  obtain ⟨r,G⟩:=Nat.exists_eq_add_of_le R.le
  rw [add_comm] at G
  subst a
  rw [Nat.add_sub_cancel] at L
  have P:=Nat.pow_pos hp.pos (n:=r+h)
  have Q:=Nat.pow_pos hq.pos (n:=b)
  apply completed C P Q
  apply solve hp hq (by omega:0<r) (demand_span P Q _ _ _) (demand_positive C H)
    _ W (T:=fun _=>(k:ℤ)) (fun _ _=>rfl)
  rw [demand_mass P Q]
  omega

theorem pass (U:hit u A=1):A.1≡u.val A.2 [ZMOD m]:=by
  by_contra N
  rw [hit,ite_eq_right N] at U
  omega

theorem actual_space (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (hm:0<m) (co:(p^a).Coprime m) (hn:0<n)
    (H:Cap (p^a*m) n f) (J:2*(p^a*m)≤V.card+d)
    (L:excess n p a≤h):
    Spaced (p^a) m p (h+1) f f V:=by
  intro u v i I j K X Y U W E
  let S:=pick (p^a) u.val f (pick m v.val f V)
  have P:i∈S:=mem_filter.mpr ⟨mem_filter.mpr ⟨I,pass Y⟩,pass X⟩
  have Q:j∈S:=mem_filter.mpr ⟨mem_filter.mpr ⟨K,pass W⟩,pass U⟩
  rw [mul_comm (p^a)] at H J
  rw [Nat.cast_pow,Int.modEq_iff_dvd] at E
  by_contra N
  have:=precision hp ha D hm co.symm hn H J v.property u.property P Q N E
  unfold excess at L
  omega

theorem actual (hp:p.Prime) (hq:q.Prime) (N:p≠q) (ha:2≤a) (hb:0<b)
    (hn:0<n) (D:d<edge p a) (H:Cap (p^a*q^b) n f) (J:2*(p^a*q^b)≤V.card+d)
    (A:Bell.Fits (p^a*q^b) 2 f V) (L:excess n p a<a) (K:d<p^(a-excess n p a)):
    FullCount (p^a*q^b) 2 f V ∧ Pair (p^a*q^b) f V:=by
  have C:=((Nat.coprime_primes hp hq).mpr N).pow_left a |>.pow_right b
  have P:=Nat.pow_pos hp.pos (n:=a)
  have Q:=Nat.pow_pos hq.pos (n:=b)
  have B:=spaced_repair hp hq C (actual_space hp ha D Q C hn H J le_rfl) A
    (by rwa [mul_comm _ 2]) L K
  refine ⟨B,(B.layers (Nat.mul_pos P Q) ?_).pair (Nat.mul_pos P Q)⟩
  rw [Nat.primeFactors_mul P.ne' Q.ne',Nat.primeFactors_pow _ (by omega:a≠0),
    Nat.primeFactors_pow _ hb.ne',hp.primeFactors,hq.primeFactors]
  exact (card_union_le _ _).trans (by simp)

end Layers


end Rect

end Torus.Projection.Energy.Fill
