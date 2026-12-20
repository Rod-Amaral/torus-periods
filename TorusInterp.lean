import TorusArc

/-!
A short interpolation argument. We will apply it to products of tangents
on a conic. The proof uses polynomials in just one variable.
-/
namespace Torus.Interp

open Polynomial Finset
variable {K ι : Type} [Field K] {d e : ℕ}

def Deg (d : ℕ) (f : K → K) : Prop :=
  ∃ P : K[X], P.natDegree ≤ d ∧ ∀ x, P.eval x = f x

variable {f g : K → K}

theorem Deg.ext (hf : Deg d f) (hg : Deg d g) {s : Finset ι} {t : ι → K}
    (hi : Set.InjOn t (s : Set ι)) (hc : d < s.card)
    (h : ∀ i ∈ s, f (t i) = g (t i)) : f = g := by
  obtain ⟨P,hP,p⟩ := hf
  obtain ⟨Q,hQ,q⟩ := hg
  have inj : Function.Injective (fun i : s => t i.val) :=
    fun i j he => Subtype.ext (hi i.property j.property he)
  have he := eq_of_natDegree_lt_card_of_eval_eq P Q inj
    (fun i => (p _).trans ((h _ i.property).trans (q _).symm))
    (by simpa using lt_of_le_of_lt (max_le hP hQ) hc)
  subst Q
  exact funext fun x => (p x).symm.trans (q x)

theorem constDeg (d : ℕ) (c : K) : Deg d (fun _ => c) :=
  ⟨C c, by simp, fun x => by simp⟩

theorem varDeg : Deg 1 (fun x : K => x) := ⟨X, by simp, fun x => by simp⟩

theorem Deg.add (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x + g x) := by
  obtain ⟨P,hP,p⟩ := hf
  obtain ⟨Q,hQ,q⟩ := hg
  exact ⟨P+Q,natDegree_add_le_of_degree_le hP hQ,fun x => by rw [eval_add,p,q]⟩

theorem Deg.sub (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x - g x) := by
  obtain ⟨P,hP,p⟩ := hf
  obtain ⟨Q,hQ,q⟩ := hg
  exact ⟨P-Q,(natDegree_sub_le _ _).trans (max_le hP hQ),fun x => by rw [eval_sub,p,q]⟩

theorem Deg.neg (hf : Deg d f) : Deg d (fun x => -f x) := by
  simpa only [zero_sub] using (constDeg d 0).sub hf

theorem Deg.scale (c : K) (hf : Deg d f) : Deg d (fun x => c * f x) := by
  obtain ⟨P,hP,p⟩ := hf
  exact ⟨C c*P,(natDegree_C_mul_le _ _).trans hP,fun x => by rw [eval_mul,eval_C,p]⟩

theorem Deg.mul (hf : Deg d f) (hg : Deg e g) : Deg (d+e) (fun x => f x * g x) := by
  obtain ⟨P,hP,p⟩ := hf
  obtain ⟨Q,hQ,q⟩ := hg
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hP hQ),fun x => by rw [eval_mul,p,q]⟩

theorem degSum {s : Finset ι} {F : ι → K → K} (h : ∀ i ∈ s, Deg d (F i)) :
    Deg d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constDeg d (0 : K)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem degProd {s : Finset ι} {F : ι → K → K} (h : ∀ i ∈ s, Deg d (F i)) :
    Deg (s.card*d) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constDeg 0 (1 : K)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha,card_insert_of_notMem ha,Nat.succ_mul, Nat.add_comm _ d]
    exact (h a (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

variable [DecidableEq ι] {s I : Finset ι} {t : ι → K}

def basis (I : Finset ι) (t : ι → K) (i : ι) (u v : K) : K :=
  ∏ j ∈ I.erase i, ((t i - t j)⁻¹ * (v - t j*u))

theorem basis_deg (hc : I.card = d+1) {i : ι} (hi : i ∈ I)
    (hf : Deg 1 f) (hg : Deg 1 g) :
    Deg d (fun x => basis I t i (f x) (g x)) := by
  have h := degProd (s:=I.erase i) (fun j _ => (hg.sub (hf.scale (t j))).scale ((t i-t j)⁻¹))
  simpa only [card_erase_of_mem hi,hc,Nat.add_sub_cancel,mul_one,basis] using h

theorem basis_scale (hc : I.card = d+1) {i : ι} (hi : i ∈ I) (t : ι → K)
    (c u v : K) : basis I t i (c*u) (c*v) = c^d * basis I t i u v := by
  unfold basis
  calc
    _ = ∏ j ∈ I.erase i, c * ((t i-t j)⁻¹ * (v-t j*u)) := by
      apply prod_congr rfl
      intro j _
      ring
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,card_erase_of_mem hi,hc,Nat.add_sub_cancel]

theorem interpolate (hc : I.card = d+1) (hi : Set.InjOn t (I : Set ι)) (hf : Deg d f) :
    f = fun x => ∑ i ∈ I, f (t i) * basis I t i 1 x := by
  apply hf.ext (degSum (s:=I) (fun i h => (basis_deg (t:=t) hc h (constDeg 1 1) varDeg).scale
    (f (t i)))) hi (by omega)
  intro j hj
  rw [sum_eq_single_of_mem j hj]
  · suffices basis I t j 1 (t j) = 1 by rw [this,mul_one]
    apply prod_eq_one
    intro i h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    rw [mul_one,inv_mul_cancel₀ (sub_ne_zero.mpr (fun e => ne (hi mem hj e.symm)))]
  · intro i _ ne
    have h : basis I t i 1 (t j) = 0 := by
      apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,hj⟩)
      simp
    rw [h,mul_zero]


/-- Skewness away from the diagonal extends to the diagonal. The extra
two samples outside the interpolation nodes are essential here. -/
theorem skew {Q : ι → K → K} (size : 2*d+2 < s.card)
    (inj : Set.InjOn t (s : Set ι)) (sub : I ⊆ s) (hc : I.card = d+1)
    (deg : ∀ i ∈ s, Deg d (Q i))
    (sk : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q i (t j) = - Q j (t i)) :
    (∀ i ∈ s, ∀ x, (∑ j ∈ I, Q j x * basis I t j 1 (t i)) = Q i x) ∧
    (∀ i ∈ s, ∀ y, (∑ j ∈ I, Q j (t i) * basis I t j 1 y) = -Q i y) := by
  have aux (i : ι) (hi : i ∈ s \ I) (y : K) :
      (∑ j ∈ I, Q j (t i) * basis I t j 1 y) = -Q i y := by
    obtain ⟨his,hni⟩ := mem_sdiff.mp hi
    have e := congrFun (interpolate hc (inj.mono sub) (deg i his).neg) y
    refine Eq.trans ?_ e.symm
    apply sum_congr rfl
    intro j hj
    rw [sk j (sub hj) i his (by rintro rfl; contradiction)]
  have left (i : ι) (hi : i ∈ s) :
      (fun x => ∑ j ∈ I, Q j x * basis I t j 1 (t i)) = Q i := by
    have dd : Deg d (fun x => ∑ j ∈ I, Q j x * basis I t j 1 (t i)) := by
      simp only [mul_comm (Q _ _)]
      exact degSum (s:=I) fun j hj => (deg j (sub hj)).scale _
    apply dd.ext (deg i hi) (inj.mono (show (↑((s \ I).erase i) : Set ι) ⊆ ↑s from
      fun _ h => (mem_sdiff.mp (mem_erase.mp h).2).1))
    · have h := Finset.card_sdiff_of_subset sub
      by_cases he : i ∈ s \ I
      · rw [card_erase_of_mem he]; omega
      · rw [erase_eq_of_notMem he]; omega
    intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact (aux j mem (t i)).trans ((sk i hi j (mem_sdiff.mp mem).1 (Ne.symm ne)).symm)
  refine ⟨fun i hi x => congrFun (left i hi) x, ?_⟩
  intro i hi y
  have deg' : Deg d (fun u => ∑ j ∈ I, Q j (t i) * basis I t j 1 u) :=
    degSum (s:=I) (fun j hj => (basis_deg hc hj (constDeg 1 1) varDeg).scale _)
  have he := deg'.ext (deg i hi).neg (inj.mono (show (↑(s.erase i) : Set ι) ⊆ ↑s from
    fun _ h => (mem_erase.mp h).2)) (by rw [card_erase_of_mem hi]; omega)
    (fun j hj => (congrFun (left j (mem_erase.mp hj).2) (t i)).trans
      (sk j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1))
  exact congrFun he y

/-- External-point obstruction. A degree-2d restriction R on a conic
transforms evenly under projection from an external point. Tangent
interpolation makes the same restriction transform oddly. -/
theorem obstruction {Q : ι → K → K} {U V R : K → K} {D : K}
    (two : (2:K) ≠ 0) (hne : D ≠ 0) (size : 2*d+2 < s.card)
    (inj : Set.InjOn t (s : Set ι)) (deg : ∀ i ∈ s, Deg d (Q i))
    (sk : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q i (t j) = -Q j (t i))
    (du : Deg 1 U) (dv : Deg 1 V) (dr : Deg (d+d) R)
    (uz : ∀ x y, U x = 0 → U y = 0 → x = y)
    (inv : ∀ x, U x ≠ 0 →
      U (V x / U x) = D / U x ∧ V (V x / U x) = D / U x * x ∧
      R (V x / U x) = (D/U x^2)^d * R x)
    (nz : ∀ i ∈ s, R (t i) ≠ 0)
    (rel : ∀ i ∈ s, U (t i) ≠ 0 → U (t i)^d * Q i (V (t i) / U (t i)) = R (t i)) :
    False := by
  obtain ⟨I,sub,hc⟩ := exists_subset_card_eq (show d+1 ≤ s.card by omega)
  obtain ⟨left,right⟩ := skew size inj sub hc deg sk
  let G (x : K) := ∑ j ∈ I, Q j x * basis I t j (U x) (V x)
  have dg : Deg (d+d) G := degSum (s:=I) fun j hj =>
    (deg j (sub hj)).mul (basis_deg hc hj du dv)
  obtain ⟨J,js,jc,jn⟩ : ∃ J ⊆ s, d+d < J.card ∧ ∀ i ∈ J, U (t i) ≠ 0 := by
    by_cases h : ∃ i ∈ s, U (t i) = 0
    · obtain ⟨i,hi,e⟩ := h
      refine ⟨s.erase i,erase_subset _ _, by rw [card_erase_of_mem hi]; omega,?_⟩
      intro j hj eq
      exact (mem_erase.mp hj).1 (inj (mem_erase.mp hj).2 hi (uz _ _ eq e))
    · push Not at h
      exact ⟨s,Subset.rfl,by omega,h⟩
  have big : G = fun x => -R x := by
    apply dg.ext dr.neg (inj.mono js) jc
    intro i hi
    have ne := jn i hi
    rw [← rel i (js hi) ne, ← mul_neg, ← right i (js hi), Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have e := basis_scale hc hj t (U (t i)) 1 (V (t i)/U (t i))
    rw [mul_one,mul_div_cancel₀ _ ne] at e
    rw [e]
    ring
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
  let x := t i
  have ne : U x ≠ 0 := jn i hi
  obtain ⟨eu,ev,er⟩ := inv x ne
  have eg : G (V x/U x) = (D/U x^2)^d * R x := by
    have e : (D/U x^2)^d = (D/U x)^d / U x^d := by rw [← div_pow,sq]; congr 1; field_simp
    rw [e, ← rel i (js hi) ne]
    change G (V x/U x) = (D/U x)^d / U x^d * (U x^d * Q i (V x/U x))
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero d ne), ← left i (js hi), Finset.mul_sum]
    unfold G
    rw [eu,ev]
    refine sum_congr rfl fun j hj => ?_
    have h := basis_scale hc hj t (D/U x) 1 x
    rw [mul_one] at h
    change Q j (V x/U x) * basis I t j (D/U x) (D/U x*x) =
      (D/U x)^d * (Q j (V x/U x) * basis I t j 1 x)
    rw [h]
    ring
  simp only [big,er] at eg
  have hn := mul_ne_zero (pow_ne_zero d (div_ne_zero hne (pow_ne_zero 2 ne))) (nz i (js hi))
  exact (mul_ne_zero two hn) (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp eg)

end Torus.Interp
