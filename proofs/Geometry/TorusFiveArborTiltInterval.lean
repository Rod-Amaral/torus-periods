import TorusFiveArborTiltExchange
import TorusFiveArborTiltShort
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
open scoped Nat

def Small (m d:ℕ):Prop:=∀p:ℕ,p.Prime → p∣m → d*d<p

theorem Abundant.every (hm:0<m) (H:Abundant m k d f V) (D:Small m d)
    {u:ℤ→ℤ} (U:Local m u):(pick m u f V).card≤k:=by
  induction m using Nat.strongRecOn generalizing V with
  | ind m ih=>
    by_cases one:m=1
    · subst m
      simpa [pick,Int.modEq_iff_dvd] using H.1 0 0
    obtain ⟨p,hp,dvd⟩:=Nat.exists_prime_and_dvd one
    let _:Fact p.Prime:=⟨hp⟩
    let r:=ordCompl[p] m
    let a:=m.factorization p
    have eq:r*p^a=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m p)
    have co:r.Coprime (p^a):=(Nat.coprime_ordCompl hp hm.ne').symm.pow_right a
    have small:r<m:=by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      have h:p∣r:=by rw [he];exact dvd
      exact Nat.not_dvd_ordCompl hp hm.ne' h
    have R:Abundant (r*p^a) k d f V:=by rwa [eq]
    have hr:0<r:=Nat.ordCompl_pos p hm.ne'
    have rd:r∣m:=Nat.ordCompl_dvd m p
    have K:=R.replace hr co (D p hp dvd) (U.compatible (Nat.ordProj_dvd m p))
    have L:=ih r small hr K (fun q h w=>D q h (w.trans rd)) (U.restrict rd)
    rw [←eq,pick_mul (u:=u) (v:=u) co (fun _=>.refl _) (fun _=>.refl _),pick_comm]
    exact L

theorem Abundant.interval (hm:0<m) (H:Abundant m k d f V) (D:Small m d)
    {u:ℤ→ℤ} (U:Local m u):
    (pick m u f V).card≤k ∧ k≤(pick m u f V).card+d:=by
  refine ⟨H.every hm D U,lower_bound hm u H.2 ?_⟩
  intro b
  exact H.every hm D (fun j hj x y xy=>(U j hj x y xy).add_right b)

open Transversal Strips

theorem ofAtMost [Fintype ι] [NeZero m] (A:AtMost m k f):Bound m k f univ:=by
  intro t c
  apply le_trans _ (A t c)
  apply card_le_card
  intro i hi
  simp only [pick,panel,mem_filter,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
    readout,col,low,sub_eq_iff_eq_add',mem_univ] at hi ⊢
  exact hi

/-- All near-saturated product projections, including cases with many
    prime factors and arbitrary complementary maxima. -/
theorem projection_interval [Fintype ι] {s:ℕ} (hm:0<m) (hr:0<r)
    (co:(r*s).Coprime (m*n)) (cap:Cap (r*m) (s*n) f)
    (size:m*tau r s≤Fintype.card ι+d) (D:Small m d) {u:ℤ→ℤ} (U:Local m u):
    (pick m u f univ).card≤tau r s ∧ tau r s≤(pick m u f univ).card+d:=by
  let _:NeZero m:=⟨hm.ne'⟩
  have H:Abundant m (tau r s) d f univ:=
    ⟨ofAtMost (projectionBound hr co cap),by simpa using size⟩
  exact H.interval hm D U

#print axioms Abundant.interval
#print axioms projection_interval

end Energy

end Torus.Projection
