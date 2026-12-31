#!/usr/bin/env python3
"""test_no_measured_number.py: tests that no measured number enters theory/. It takes about a minute and no arguments.

1. IMPORTS  No file of theory/ imports a measurement, opens a file, or takes anything from the environment. The whole
            theory is then run while the folder comparison/ cannot be imported.
2. TEXT     Every number written in theory/ is compared with the measured ones, those of comparison/measured.py and a
            list of others. A number that looks like a measured one may only say at which masses, couplings, or units
            a borrowed result was computed, and ORIGINS names the move of part 4 that tests this. An agreement by
            chance is listed in CHANCE with its place and its value.
3. VALUES   No borrowed value is a measured number, or the ratio of one to the mass of the electron, the proton, or
            the Z, to v, or to the pion's decay constant, except those listed in CHANCE.
4. MOVES    These masses, couplings, and units are moved by 10%, one kind at a time, and the borrowed results are
            rewritten for the new ones, as a map is for a new origin. No value of ours may change.
5. CONTROLS A measured number is put into theory/ on purpose, in nine ways, and the test must find each.
"""
import ast
import builtins
import math
import re
import sys
import textwrap
import time
import types
from contextlib import contextmanager
from pathlib import Path


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
MODULES = ('register', 'inputs', 'counts', 'gravity', 'borrowed', 'running', 'masses', 'mixing', 'neutrinos',
           'decays', 'solution', 'asymmetry', 'cosmology', 'hadrons', 'uncertainties')
TEXT = {name: (HERE/'theory'/(name + '.py')).read_text(encoding='utf8') for name in MODULES}
MAY_IMPORT = {'math', 'itertools', 'collections', 'contextlib', 'numpy', 'scipy', ''} | set(MODULES)
BY = 1.10
# the temperature, the wave number, and the scale at which the test evaluates the theory; any others would do
SEEN_AT = dict(t=4.59628e-10, k_over_T=math.exp(-61.86), mu=3900.0)

# measured numbers beside those of comparison/measured.py: constants, masses, and rates of CODATA and the
# Particle Data Group
OTHERS = {'m_e (MeV)': .51099895069, 'm_mu (MeV)': 105.6583755, 'm_p (MeV)': 938.27208943,
          'm_n (MeV)': 939.56542194, 'T_CMB (K)': 2.7255, 'Planck mass': 1.220890e19, 'G_F': 1.1663785e-5,
          'M_Z, 2018': 91.1876, 'M_W, 2018': 80.379, 'm_t, 2017': 173.1, 'm_t, 2024': 172.57,
          'm_H, 2022': 125.25, 'm_H, 2024': 125.20, 'M_B': 5.27972, 'M_Bs': 5.36693, 'M_K0': .497611,
          'M_pi0': .1349768, 'f_pi': .1305, 'f_K': .1557, 'M_Ds': 1.96835, 'M_D': 1.86966, 'M_D*': 2.01026,
          'tau_mu': 2.1969811, 'B(deuteron)': 2.224566, 'm_c': 1.2730, 'm_b': 4.183, 'm_b, lattice': 4.195,
          'f_Bs': .2303, 'm_s, 2024': 93.5, 'h': .6736, 'omega_b, 2018': .02237, 'Y_p, 2018': .2454,
          'z*': 1089.92, 'r_d': 147.09, 'theta*': 1.04110, 'alpha_s, average': .1180, 'alpha_s, 2018': .1181,
          '1/alpha(M_Z)': 127.930, 'Re A_0': 3.3201, 'Re A_2': 1.479, 'g_A, whole': 1.2753, 'r_p': .84075,
          'p to e': 1836.152673426, 'm_N, mean': 938.919, 'rho_D^3': .176, 'Rydberg (MHz)': 3.289841960e9,
          'weak angle': .23118}

# the name that holds such a number -> the move that tests it
ORIGINS = {name: move for move, names in {
    'units': 'sigma_ud sigma_s fBs_fpi fBsB_fpi _MB Bs_line Bd_line MB_POINT Lambda_N Sigma_N Xi_N '
             'Omega_N _over_xi Kstar_Xi rho_Xi SIGMA _DK eta_fpi etap_fpi phi_fpi omega_w0 _U1 _JPSI Jpsi_mc '
             'Ups_mb PLACE_C light_X split_qed em_pion kaon_split kaon_light kaon0_light _UNIT',
    'fits': 'V_PUBLISHED w_mass REF_QUARTIC REF_TOP Q_POLE z_pole w_loops HIGGS_POINT higgs_width '
            'MUON_PAIR_POINT TOP_AT',
    'strength': 'REF_ALPHA top_yukawa top_width', 'running': 'HVP_POINT',
    'plasma': 'FIT_T CMB_POINT cmb_ruler TRANSFER_T', 'heavy': 'MES_AT', 'muon': 'HVP_AT',
    'points': 'POINTS PIPI_AT', 'lifetimes': 'PLACE_B PLACE_S darwin', 'kaon': 'kappa_plus CHARM_AT',
    'structure': 'S8_AT FOREST_AT', 'elements': 'ELEMENT_PLACES helium', 'low energy': 'LOW_ANGLE_AT',
    'atoms': 'LEVELS_ALPHA _HARTREE ps_triplet ps_1s_2s ps_2s_2p0 ps_2s_2p1 ps_2s_2p2 ps_2s_1p1 uranium_shift',
    }.items() for name in names.split()}
# published loops: polynomials in the couplings or in a coordinate, whose coefficients of three figures agree with
# some measured number by chance
LOOPS = {'beta_45', 'gamma_45', 'step_a_34', 'step_m_34', 'pole_234', 'adler_234', 'tau_series', 'ALPHA_QCD_3',
         'alpha_qcd', 'sm_yukawa_two', 'sm_three', 'higgs_field_23', 'weinberg_23', 'last_scattering',
         'positronium_para', 'positronium_ortho', 'hadron_series', 'Z3'}
# agreements by chance: (its place, the number as written, or the borrowed value to five figures): what the number is.
# Any other number in the same place fails the test.
CHANCE = {
    ('check_integers', '4455'): 'our own integer, a count of ways',
    ('check_integers', '172'): 'our own integer, the number of records',
    ('SOFT', '1.09'): 'the momentum below which a part of lattice QCD\'s polarization fades, in nucleon masses',
    ('SLOPE_C', '1.09'): 'the slope of the Upsilon\'s mass in the bottom quark\'s',
    ('split_qcd', '1.083'): 'the lattice\'s part of m_n - m_p',
    ('r2_n', '.147'): 'a radius of lattice QCD',
    ('QUARK_ANGLES', '0.000224'): 'the strange quark\'s own part of the Z\'s weak angle (awramik2006)',
    ('R_ABOVE', '8.380'): 'an energy at which R is computed, in GeV',
    ('transfer', '44.5'): 'a number of the fitted transfer function',
    ('SHIFTS', '0.0222'): 'an error of a borrowed number',
    ('handedness_rates', '1.48'): 'the top quark\'s part in the rate at which a handedness changes (bodeker2019)',
    ('amu_qed', '116584718.8'): 'the share of photons and leptons, 99.994% of the muon\'s moment: computed',
    ('amu_qed', '1.1658e+08'): 'the share of photons and leptons, to five figures',
    ('angle_zero', '0.238915'): 'the weak angle at rest, by loops from that at M_Z (erler2024)',
    ('pole_light', '0.00016514'): '27 MeV of 163.5 GeV, the bottom and charm quarks\' masses in the top\'s pole '
                                  '(arXiv:1605.03609, Sec. 5); it looks like |V_cb| over v',
    ('t0_star', '1.0003'): 'the ratio of two lattice scales, nearly one; it looks like f_pi over f_pi',
    ('fK_fpi', '1.193'): 'f_K/f_pi of lattice QCD, which agrees with the measured one (flag2024)',
    ('landau_vev', '1.0015'): 'two vevs of one theory, near one (martin2025); it looks like m_n/m_p',
    ('w_quarks', '0.99951'): 'loops, near one (pdg2026, the W\'s decays)',
    ('kaon_line', '5.2348'): 'a slope of lattice QCD (bazavov2018)',
    ('hvp', '0.008464'): 'the hadrons\' share of alpha\'s running at 3 GeV (conigli2026b)',
    ('SigmaS_Xi', '1.0501'): 'two hadrons of lattice QCD (durr2008, etmc2023b)',
    ('a02', '-0.043995'): 'a scattering length of lattice QCD (flag2021)',
    ('X_top', '1.481'): 'the loop of the top quark in K -> pi nu nu (buras2015)',
    ('amu_hlbl', '125.1'): 'light by light in the muon\'s moment, 1e-11 (aliberti2025); it looks like m_H'}


@contextmanager
def measurements_out_of_reach():
    """while such a block runs, the folder comparison/ cannot be imported."""
    real = builtins.__import__

    def guarded(name, *a, **k):
        if name.split('.')[0] in ('comparison', 'references'):
            raise ImportError('theory/ imports ' + name)
        return real(name, *a, **k)
    builtins.__import__ = guarded
    try:
        yield
    finally:
        builtins.__import__ = real


def load(edit=None, patch=None, held=None, place=None):
    """the theory, loaded once more from its text under another name. edit: {module: function of its text}. patch: a
    function of the module of borrowed numbers, called before any other module imports it. held: values that the
    register gives to all others in the place of ours. place: the energy at which held quark masses are quoted."""
    package = types.ModuleType('trial')
    package.__path__ = []
    sys.modules['trial'] = package
    for name in MODULES:
        module = types.ModuleType('trial.' + name)
        module.__package__ = 'trial'
        sys.modules['trial.' + name] = module
        setattr(package, name, module)
        source = (edit or {}).get(name, lambda s: s)(TEXT[name])
        exec(compile(source, name + '.py', 'exec'), module.__dict__)
        if patch and name == 'borrowed':
            patch(module)
        if name == 'register':
            module.HELD.update(held or {})
            module.PLACE.update({'quarks': place} if place else {})
    return package


def theory(edit=None, patch=None):
    """(the theory, loaded once more; everything that it gives)."""
    with measurements_out_of_reach():
        package = load(edit, patch)
        return package, values_of(package)


def values_of(T):
    """everything that the theory gives, in units of m_e, at SEEN_AT."""
    s, t = T.solution.Solution(), SEEN_AT['t']
    out = {k: getattr(s, k) for k in ('Ma', 'newton', 'alpha_s', 'v', 'MZ', 'MW', 'Mh', 'Mt', 'mb', 'mc', 's2',
                                      'dhad', 'muon', 'm_tau')}
    out.update(alpha=T.counts.ALPHA, proton=T.counts.PROTON, G_Lambda=T.gravity.G_LAMBDA,
               m_s=s.quark_mass('s', SEEN_AT['mu']))
    out.update(('ratio ' + k, x) for k, x in s.quark_mass_ratios(SEEN_AT['mu']).items())
    out.update(('V%d%d' % (i, j), abs(s.V[i, j])) for i in range(3) for j in range(3))
    out.update(('nu ' + k, x if k != 'm' else sum(x)) for k, x in s.nu.items())
    out.update(('Z ' + k, x) for k, x in s.Z.items())
    out['dm_d'], out['dm_s'] = T.mixing.mixing_of_b(s)
    out.update(Bs_mumu=T.mixing.b_to_muons(s), kaons=T.mixing.kaons_short(s), kaons_long=T.mixing.kaons_long(s))
    out['W width'], out['W share'] = T.decays.w_boson(s)
    out.update(top=T.decays.top_width(s), Higgs=T.decays.higgs_width(s)[0], tau=T.decays.tau_width(s))
    out['para'], out['ortho'] = T.decays.positronium_rates()
    out.update(('level ' + k, x) for k, x in T.decays.positronium_levels().items())
    out.update(('hadron ' + k, x) for k, x in T.hadrons.values(s).items())
    perturbations = T.cosmology.Perturbations().spectrum(SEEN_AT['k_over_T'])
    out.update(('perturbations ' + k, x) for k, x in perturbations.items())
    sky = T.cosmology.Sky(s)
    seen = sky.look(t)
    out.update(theta=seen['theta'], matter=seen['matter'], relic=sky.ratio, eta=sky.eta,
               omega_b=sky.ob/T.borrowed.FIT_GAMMA*T.borrowed.FIT_T)
    out.update(('later ' + k, x) for k, x in T.cosmology.later(sky, t, perturbations, s.newton).items())
    return {k: float(x) for k, x in out.items()}


# --- 1. imports -----------------------------------------------------------------------------------------------
def imports(texts):
    """what the theory imports beside itself and mathematics, and its calls that could open a file."""
    bad = []
    for name, text in texts.items():
        for node in ast.walk(ast.parse(text)):
            found = [a.name for a in node.names] if isinstance(node, ast.Import) else []
            if isinstance(node, ast.ImportFrom):
                found = [node.module or ''] if node.module or not node.level else [a.name for a in node.names]
            bad += ['theory/%s.py imports %s' % (name, m) for m in found if m.split('.')[0] not in MAY_IMPORT]
            if isinstance(node, ast.Call) and getattr(node.func, 'id', '') in ('open', 'exec', 'eval',
                '__import__', 'input'):
                bad.append('theory/%s.py calls %s' % (name, node.func.id))
    return bad


# --- 2. the text ----------------------------------------------------------------------------------------------
def measured_numbers():
    """(every measured number with at least four figures, by name; the core of them, the constants and OTHERS)."""
    from comparison import measured as m, values
    core = dict(OTHERS)
    core.update((k, abs(x.value)) for table in (m.LATEST, m.AVERAGE) for k, x in table.items()
                if values.GROUP_OF[k] == values.CONSTANTS and x.value)
    core.update((k, abs(x)) for k, x in vars(m).items() if k.isupper() and isinstance(x, float)
                and 'ERROR' not in k)
    for unit, names in ((m.GEV, ('M_Z', 'v', 'm_H', 'm_t', 'M_W')), (m.MEV, ('m_tau', 'm_s', 'pi+', 'K+'))):
        core.update((k + ' over m_e', x.value/unit) for k, x in m.LATEST.items() if k in names)
    rest = {k: abs(x.value) for table in (m.LATEST, m.AVERAGE) for k, x in table.items()
            if figures_of(repr(x.value)) > 3}
    return dict(rest, **core), core


def owner(node):
    """the name that a statement at the top of a file defines, or the entry that it makes."""
    if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
        return node.name
    if isinstance(node, ast.Assign):
        target = node.targets[0]
        return getattr(target.elts[0] if isinstance(target, ast.Tuple) else target, 'id', '?')
    if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call) and getattr(node.value.func, 'id',
        '') == 'number':
        return node.value.args[0].value
    return '?'


def written(texts):
    """(file, owner, line, the number as written, its value) for every number in the text."""
    for name, text in texts.items():
        lines = text.encode().split(b'\n')
        for top in ast.parse(text).body:
            for n in ast.walk(top):
                if isinstance(n, ast.Constant) and type(n.value) in (int, float) and n.value:
                    written = lines[n.lineno - 1][n.col_offset:n.end_col_offset].decode()
                    yield name, owner(top), n.lineno, written, n.value


def figures_of(token):
    """how many figures a written number has."""
    digits = token.lower().lstrip('-').split('e')[0]
    return len(digits.replace('.', '').lstrip('0') if '.' in digits else digits.strip('0'))


def looks_like(token, x, known):
    """the measured numbers that a written one agrees with to all its figures: four and more against all of
    them, by any power of ten, and three against the core, in GeV or in MeV."""
    figures = figures_of(token)
    if figures < 3 or abs(math.log10(abs(x)) % 1) < 1e-12:
        return []
    out = []
    for name, m in known[figures == 3].items():
        q = abs(x/m)
        p = round(math.log10(q))
        if figures == 3 and p not in (0, 3, -3):
            continue
        if abs(q/10.0**p - 1) < 2e-4 or '%.*e' % (figures - 1, m*10.0**p) == '%.*e' % (figures - 1, abs(x)):
            out.append(name)
    return out


def read_text(texts, known):
    """(how many numbers there are, {(owner, move): those that a move tests}, faults)."""
    count, places, bad = 0, {}, []
    for name, who, line, token, x in written(texts):
        count += 1
        like = looks_like(token, x, known)
        if not like or (who, token) in CHANCE or name == 'borrowed' and who in LOOPS:
            continue
        if name == 'borrowed' and who in ORIGINS:
            places.setdefault((who, ORIGINS[who]), []).append(token)
        else:
            bad.append('theory/%s.py:%d, %s: %s looks like %s' % (name, line, who, token, ', '.join(like[:2])))
    return count, places, bad


# --- 3. the borrowed values -----------------------------------------------------------------------------------
UNITS = {'m_e': .51099895069e-3, 'm_p': .93827208943, 'M_Z': 91.1879, 'v': 246.21965, 'f_pi': .1305, 'one': 1.0}


def read_values(borrowed, known):
    """borrowed values that are a measured number, or its ratio to a unit: to a part in 5000, or, for the core,
    to all figures of the measured one."""
    bad, every, core = [], *known
    for entry, x in borrowed.TABLE.items():
        if x.value is None or entry in ORIGINS or (entry, '%.5g' % x.value) in CHANCE:
            continue
        figures = figures_of(repr(x.value))
        for unit, u in UNITS.items():
            ours = abs(x.value*u)
            for name, m in every.items():
                power = round(math.log10(ours/m)) if ours else 1
                if figures < 3 or power not in (0, 3, -3):
                    continue
                there = m*10.0**power
                of_core = min(figures_of(repr(m)), 4) if name in core else 0
                if figures > 3 and abs(ours/there - 1) < 2e-4 or of_core > 2 and (
                        '%.*e' % (of_core - 1, ours) == '%.*e' % (of_core - 1, there)):
                    bad.append('%s = %.6g is %s over %s' % (entry, x.value, name, unit))
    return bad


def chance_missing(known):
    """entries of CHANCE without an agreement."""
    from theory import borrowed
    met = {(who, token) for _, who, _, token, x in written(TEXT) if looks_like(token, x, known)}
    names = {(entry, '%.5g' % x.value) for entry, x in borrowed.TABLE.items() if x.value is not None}
    return ['%s, %s in CHANCE agrees with no measured number' % pair for pair in CHANCE if pair not in met | names]


# --- 4. the moves ---------------------------------------------------------------------------------------------
def replaced(text, *pairs):
    """the text with each old piece, which must occur, replaced by the new one; @ stands for the factor of
    the move."""
    for old, new in pairs:
        if old not in text:
            raise AssertionError('not in the text: ' + old)
        text = text.replace(old, new.replace('@', repr(BY)))
    return text


def units_moved(text):
    """every MeV of a lattice, that is, the measured hadron by which it is set. The numbers of one calculation change
    together."""
    text, n = re.subn(r'(?<![\w.])([\d.]+)/(130\.5|130\.4|938|1318|475)\b(?!\*\*)',
                      r'(\1*%r)/(\2*%r)' % (BY, BY), text)
    assert n >= 28, n
    return replaced(text, ('_MB = mean_of((4.195, 0.014), (4.26, 0.10))[0]',
                           '_MB = @*mean_of((4.195, 0.014), (4.26, 0.10))[0]'),
                    ('5.36693/_MB', '5.36693*@/_MB'), ('5.27972/_MB', '5.27972*@/_MB'),
                    ('_MB/0.1305', '_MB/(0.1305*@)'),
                    ('mean_of(*((m/n, hypot(e, m*d/n)/n) for m, e, n, d in sets))',
                     'mean_of(*((m/n, hypot(e, m*d/n)/n) for m, e, n, d in ([@*x for x in s] for s in sets)))'),
                    ('x = m*unit/(given.Xi_N*1.9552)',
                     'm, e, unit = m*@, e*@, unit/@\n    x = m*unit/(given.Xi_N*1.9552)'),
                    ('778.0*0.1736/197.3269804', '778.0*@*(0.1736/@)/197.3269804'),
                    ('_U1, _U2 = FPI/.1305, .1736/', '_U1, _U2 = FPI/(.1305*@), .1736/@/'),
                    ('3.0969*_U1', '3.0969*@*_U1'), ('1.273*_U1', '1.273*@*_U1'),
                    ('1.2719*_U1', '1.2719*@*_U1'), ('.0078*_U1', '.0078*@*_U1'),
                    ('3.0898*_U2', '3.0898*@*_U2'), ('1.2933*_U2', '1.2933*@*_U2'),
                    ('hypot(.0031, 2*1.16*.0119)*_U2', 'hypot(.0031, 2*1.16*.0119)*@*_U2'),
                    ('9460.40/4202.0, ', '9460.40*@/(4202.0*@), '),
                    ('1.273/.1305*FPI, 4.202/.1305*FPI', '1.273*@/(.1305*@)*FPI, 4.202*@/(.1305*@)*FPI'),
                    ('return split/2.41, ', 'return split*@/(2.41*@), '),
                    ('1.14*0.4111/', '1.14*@*(0.4111/@)/'), ('-1.00*0.4111/', '-1.00*@*(0.4111/@)/'),
                    ('4.622*.40795/', '4.622*@*(.40795/@)/'), ('4.534*.40698/', '4.534*@*(.40698/@)/'),
                    ('-5.950e3/2.380/197.3269804*.40795', '-5.950e3*@**2/(2.380*@)/197.3269804*(.40795/@)'),
                    ('(2.047 + .154*1.2612)*1e-3*1e6*(.40795/',
                     '(2.047 + .154*1.2612)*@**2*1e-3*1e6*(.40795/@/'),
                    ('.154*1.2612e-3*1e6*(.40795/', '.154*@**2*1.2612e-3*1e6*(.40795/@/'),
                    ('105.6583755*.1724/', '105.6583755*@*(.1724/@)/'),
                    ('_UNIT = FPI/.1305', '_UNIT = @*FPI/(.1305*@)'))


def change(B, name, by):
    """one borrowed value, rewritten."""
    B.TABLE[name] = B.TABLE[name]._replace(value=by(B.TABLE[name].value))


def points_moved(B):
    """the pion and the kaon at which each lattice quotes its results, 21% in the quark masses."""
    old = {k: B.quarks_at(k) for k in B.POINTS}
    B.POINTS = {k: (a*BY, b*BY) for k, (a, b) in B.POINTS.items()}
    new = {k: B.quarks_at(k) for k in B.POINTS}

    def step(point, a, b):
        x = [n/o for n, o in zip(new[point], old[point])]
        return x, 1 + a*(x[0] - 1) + b*(x[1] - 1)
    entry = dict(fBs='fBs_fpi', fK='fK_fpi')
    for name, (point, a, b) in B.CARRY.items():
        x, f = step(point, a, b)
        if name == 'hvp':
            change(B, name, lambda v: v + f - 1)
            f = 1.0
        else:
            change(B, entry.get(name, name), lambda v: v*f)
        if name == 'fBs':
            change(B, 'fBsB_fpi', lambda v: v*f)
        B.CARRY[name] = point, a*x[0]/f, b*x[1]/f
    x, f = step('rqcd', B.given.sigma_ud, B.given.sigma_s)
    change(B, 'mN_t0', lambda v: v*f)
    change(B, 'sigma_ud', lambda v: v*x[0]/f)
    change(B, 'sigma_s', lambda v: v*x[1]/f)
    F, nucleon = {}, f
    for name, (a, b) in B.SIGMA.items():
        point = 'fpi' if name in ('omega', 'phi') else 'rqcd'
        x, F[name] = step(point, a, b)
        B.SIGMA[name] = a*x[0]/F[name], b*x[1]/F[name]
    for name in ('Lambda', 'Sigma', 'Omega', 'Xi'):
        change(B, name + '_N', lambda v: v*F[name]/nucleon)
    for name in ('Delta', 'rho', 'SigmaS', 'XiS', 'Kstar'):
        change(B, name + '_Xi', lambda v: v*F[name]/F['Xi'])
    change(B, 'phi_fpi', lambda v: v*F['phi'])
    change(B, 'omega_w0', lambda v: v*F['omega'])
    a, b = old['fpi'], new['fpi']
    d_pion, d_kaon = B.given.pion_line*(b[0] - a[0]), B.given.kaon_line*(sum(b) - sum(a))
    d_eta = (4*d_kaon - d_pion)/3
    for name, d in (('eta_fpi', d_eta), ('etap_fpi', 2*d_kaon - d_eta)):
        change(B, name, lambda v: math.sqrt(v*v + d/B.given.fpi_t0**2))
    x = b[0]/a[0]
    change(B, 'g_A', lambda v: v + B.GA_SLOPE*(x - 1))
    change(B, 'a02', lambda v: v*BY**2)
    change(B, 'amu_hvp', lambda v: v*x**(B.HVP_PION/2))
    B.GA_SLOPE *= x
    B.PIPI_AT *= BY


def fits_moved(B):
    """the unit of the fits, so that v is not 246.22 in it."""
    from theory import borrowed as real
    b = BY
    B.V_PUBLISHED, B.REF_TOP, B.REF_HIGGS, B.Q_POLE = (x*b for x in (B.V_PUBLISHED, B.REF_TOP, B.REF_HIGGS,
            B.Q_POLE))
    B.w_mass = lambda H, t, d, a, Z: b*real.w_mass(H/b, t/b, d, a, Z/b)
    B.top_yukawa = lambda t, H, a: real.top_yukawa(t/b, H/b, a)
    B.higgs_quartic = lambda t, H: real.higgs_quartic(t/b, H/b)
    B.z_mass = lambda y, v: b*real.z_mass(y, v/b)
    B.vev_of_fermi = lambda y, v: b*real.vev_of_fermi(y, v/b)

    def z_pole(H, t, a, d, Z):
        power = dict(GZ=1, Ge=1, Gnu=1, had=-2)
        return {k: x*b**power.get(k, 0) for k, x in real.z_pole(H/b, t/b, a, d, Z/b).items()}

    def higgs_width(*m):
        width, shares = real.higgs_width(*[x/b for x in m[:-1]], m[-1])
        return width*b, shares
    B.z_pole, B.higgs_width = z_pole, higgs_width


def strength_moved(B):
    """the strong coupling about which the fits are expanded: each is a polynomial in it, drawn again through four
    points."""
    from theory import borrowed as real
    at = [0.130*(1 + d) for d in (-.10, -.04, .04, .10)]

    def drawn(f, a):
        w = [math.prod((a - y)/(x - y) for y in at if y != x) for x in at]
        v = [f(x) for x in at]
        if isinstance(v[0], dict):
            return {k: sum(c*u[k] for c, u in zip(w, v)) for k in v[0]}
        return sum(c*u for c, u in zip(w, v))
    B.w_mass = lambda H, t, d, a, Z: drawn(lambda x: real.w_mass(H, t, d, x, Z), a)
    B.top_yukawa = lambda t, H, a: drawn(lambda x: real.top_yukawa(t, H, x), a)
    B.top_width = lambda a: drawn(real.top_width, a)
    B.z_pole = lambda H, t, a, d, Z: drawn(lambda x: real.z_pole(H, t, x, d, Z), a)
    B.higgs_width = lambda *m: (drawn(lambda x: real.higgs_width(*m[:-1], x)[0], m[-1]), {})
    d = 0.02*B.REF_ALPHA
    B.REF_ALPHA += d
    change(B, 'landau_vev', lambda v: v*(1 - 0.0049*d))


def running_moved(B):
    """alpha_s, m_c, and m_b at which the published running from 3 GeV to M_Z was computed."""
    from theory import running as real
    from theory.solution import Solution
    old = B.HVP_POINT
    B.HVP_POINT = new = dict(old, alpha_s=old['alpha_s']*1.02, mc=old['mc']*BY, mb=old['mb']*BY)
    s = Solution()
    coupling = s.q.a(old['split']*s.MZ)  # ours at 3 GeV, at which the charm quark's mass is carried to ours

    def run(at):
        """the running, and the charm quark's part of it below, with M_Z as the unit."""
        q = lambda x: real.QCD(x, at['mb'], 2.0, 1.0, alpha_s=at['alpha_s'])
        charm = lambda x: (lambda r: r.mc*real.run_qcd(r.a4c, r.mc, at['split'], 4)[1])(q(x))
        x = real.brentq(lambda x: charm(x) - at['mc']*at['split'], .010, .019, xtol=1e-9)
        return (real.ALPHA/(3*math.pi)*real.adler_integral(q(x), at['split'], 1.0),
                real.ALPHA/(3*math.pi)*real.charm_at(at['mc'], 1.0, coupling))
    (high, low), (high_old, low_old) = run(new), run(old)
    change(B, 'hvp_high', lambda v: v + high - high_old)
    change(B, 'hvp', lambda v: v + low - low_old)


def plasma_moved(B):
    """the temperature and the strength of gravity in the omegas of the fits. An omega is a density at that
    temperature times 8 pi G/3 over (100 km/s/Mpc)^2."""
    from theory import borrowed as real, cosmology
    b, g = BY, BY
    B.FIT_T *= b
    B.FIT_GAMMA *= b**4*g
    B.THETA_LOAD /= b**4*g
    B.last_scattering = lambda x, m: tuple((z + 1)/b - 1 for z in real.last_scattering(x/(b**3*g), m/(b**3*g)))
    at = B.CMB_POINT  # the published solution, with its expansion at the new temperature
    sky = cosmology.Sky.of(at['ob'], at['oc'], [0, 0, at['nu']], at['h'], N_eff=at['N_eff'])
    B.CMB_POINT = dict(at, ob=at['ob']*b**3*g, oc=at['oc']*b**3*g, h=math.sqrt(g)*sky.E(math.log(b)))
    change(B, 'cmb_ruler', lambda v: v/(b*math.sqrt(g)))


def heavy_moved(B):
    """the charm and the bottom quark at which the J/psi, the Upsilon, R(D), and R(D*) are quoted."""
    from theory.hadrons import decay_ratio
    for name, place, slope in (('Jpsi_mc', 'PLACE_C', B.SLOPE_C), ('Ups_mb', 'PLACE_U', B.SLOPE_U)):
        a = getattr(B, place)
        change(B, name, lambda v: (v*a + slope*(a*BY - a))/(a*BY))
        setattr(B, place, a*BY)
    old = B.MES_AT
    d = B.SLOPE_D*old['c']*(BY - 1)
    B.MES_AT = new = dict(old, c=old['c']*BY, D=old['D'] + d, Dst=old['Dst'] + d)
    for name, meson, star in (('R_D', 'D', False), ('R_Dst', 'Dst', True)):
        ratio = (decay_ratio(x['B'], x[meson], x['tau'], star) for x in (new, old))
        f = next(ratio)/next(ratio)
        change(B, name, lambda v: v*f)


def muon_moved(B):
    """the muon's mass in the unit of the hadrons' polarization."""
    from theory import hadrons, solution
    s = solution.Solution()
    power = hadrons.polarization_power(hadrons.MUON*s.flow())
    B.HVP_AT *= BY
    change(B, 'amu_hvp', lambda v: v*BY**power)
    change(B, 'amu_hlbl', lambda v: v*BY**2)


def lifetimes_moved(B):
    """m_b, m_c, alpha_s, and |V_cb| at which the b hadrons' lifetimes and B -> X_s gamma were computed, and
    the Darwin term."""
    old = B.PLACE_B
    B.PLACE_B = dict(mb=old['mb']*BY, mc=old['mc']*BY, als=old['als']*1.02, vcb=old['vcb']*BY)
    d = math.log(BY), math.log(BY), .02*old['als'], math.log(BY)
    for name, slopes in B.B_SLOPES.items():
        change(B, name, lambda v: v + sum(a*x for a, x in zip(slopes, d)))
    change(B, 'darwin', lambda v: v - .0176)
    change(B, 'tauB0', lambda v: v + B.DARWIN_SLOPE*.0176)
    at = B.PLACE_S
    B.PLACE_S = dict(mb=at['mb']*BY, als=at['als']*1.02, vts=at['vts']*BY)
    change(B, 'X_s_gamma', lambda v: v*BY**2*math.exp(5*(B.KINETIC[0]*math.log(BY)
            + B.KINETIC[1]*.02*at['als'])))


def kaon_moved(B):
    """the top and the charm quark at which the loops of K -> pi nu nu were computed."""
    from theory import borrowed as real
    change(B, 'X_top', lambda v: v*BY**1.15)
    B.TOP_AT *= BY
    B.CHARM_AT = {k: x*BY for k, x in B.CHARM_AT.items()}
    B.p_charm = real.p_charm


def structure_moved(B):
    """the densities at which the clustering of matter and the Lyman-alpha forest were computed."""
    from theory import cosmology as c
    t = SEEN_AT['t']
    old, forest = B.S8_AT, B.FOREST_AT
    B.S8_AT = new = {k: x*(1.02 if k != 'ns' else 1) for k, x in old.items()}
    size = lambda at: math.sqrt(at['A'])*c.clustering(at['ob'], at['oc'], at['h'], at['ns'], t)
    change(B, 'sigma8', lambda v: v*size(new)/size(old))
    B.FOREST_AT = later = {k: x*(1.02 if k != 'ns' else 1) for k, x in forest.items()}
    (power, slope), (power_old, slope_old) = (c.forest_shape(**at, t=t) for at in (later, forest))
    change(B, 'forest_power', lambda v: v*power/power_old)
    change(B, 'forest_slope', lambda v: v + slope - slope_old)


def atoms_moved(text):
    """the alpha at which the levels of positronium and of uranium were summed, and with it the unit of their
    MHz and eV."""
    text = replaced(text, ('LEVELS_ALPHA = 1/137.035999177', 'LEVELS_ALPHA = @/137.035999177'),
                    ('_HARTREE = 6.579683920499856e9', '_HARTREE = @**2*6.579683920499856e9'),
                    ('1233607222.12/', '@**2*1233607222.12/'), ('265.3/(', '@**2*265.3/('))
    return replaced(text, *((x + '/(_HARTREE', '@**4*' + x + '/(_HARTREE')
                            for x in ('203391.69', '18498.25', '13012.41', '8626.71', '11185.37')))


def start_moved(text):
    """the values at which the solver starts."""
    start = re.search(r'START = dict\((.*)\)', text).group(1)
    pairs = [x.split('=') for x in start.split(', ')]
    return text.replace(start, ', '.join('%s=%r' % (k, float(x)*(BY if i % 2 else 1/BY))
                                         for i, (k, x) in enumerate(pairs)))

MOVES = (
    ('the MeV of the lattices', dict(edit=dict(borrowed=units_moved)), 1e-10),
    ('the pion and the kaon at which each lattice is quoted, 21% in the quarks', dict(patch=points_moved), 3e-4),
    ('the unit of the fits, and with it v, M_Z, M_W, m_H, and m_t', dict(patch=fits_moved), 1e-6),
    ('alpha_s about which the fits are expanded', dict(patch=strength_moved), 1e-6),
    ('alpha_s, m_c, and m_b at which the running above 3 GeV was computed', dict(patch=running_moved), 1e-6),
    ("the temperature and G in the fits' densities *", dict(patch=plasma_moved), 1e-4),
    ('the charm and bottom quarks at which mesons and R(D), R(D*) are quoted', dict(patch=heavy_moved), 1e-9),
    ("the muon's mass in the unit of the hadrons' polarization", dict(patch=muon_moved), 1e-9),
    ('m_b, m_c, alpha_s, and |V_cb| at which the lifetimes were computed', dict(patch=lifetimes_moved), 1e-9),
    ('the top and the charm quark at which K -> pi nu nu was computed', dict(patch=kaon_moved), 1e-9),
    ('the densities at which the clustering of matter was computed', dict(patch=structure_moved), 1e-9),
    ('the alpha at which the levels of atoms were summed', dict(edit=dict(borrowed=atoms_moved)), 1e-10),
    ('the values at which the solver starts', dict(edit=dict(solution=start_moved)), 1e-6))


# --- 5. the controls ------------------------------------------------------------------------------------------
CONTROLS = (
    ('1/alpha as measured, for its count', 'counts',
     "out('alpha', SURE_MEASUREMENT*SUM_ROOTS/REGISTER)", "out('alpha', 1/137.035999177)"),
    ('m_p/m_e as measured, for its count', 'counts', "out('m_p', (", "out('m_p', 1836.15267343 + 0*("),
    ('the bit scale of the measured G', 'gravity', 'handed_over(exp(', 'handed_over(1.43487427e22 + 0*exp('),
    ('m_tau in MeV, over m_e', 'masses', 'return M - (hadron_share', 'return 3477.36 - 0*(hadron_share'),
    ("the pion's measured constant in the lattice's unit", 'borrowed',
     "number('fpi_t0', 0.26979,", "number('fpi_t0', 0.1305/0.93827*1.9552,"),
    ('m_s as measured, for a lattice ratio', 'borrowed',
     "number('B_K', 0.7627,", "number('B_K', 92.9/121.8,"),
    ('|V_cb| over v in the place of pole_light', 'borrowed',
     "number('pole_light', 1.6514e-4,", "number('pole_light', 0.041994/246.21965,"),
    ('M_Z in the vev', 'solution',
     'z, v = borrowed.z_mass(y, V)', 'z, v = 91.1879 + 0*borrowed.z_mass(y, V)'),
    ('a measurement by import', 'cosmology',
     'import numpy as np', 'import numpy as np\nfrom comparison.measured import T_NOW'))


def faults(texts, known):
    """the faults that the first three parts of the test find in a text of the theory."""
    bad = imports(texts) + read_text(texts, known)[2]
    try:
        module = types.ModuleType('control')
        exec(compile(texts['borrowed'], 'borrowed.py', 'exec'), module.__dict__)
        bad += read_values(module, known)
    except Exception as error:
        bad.append('the text does not run: %s' % error)
    return bad


def main():
    begin, known, failed = time.time(), measured_numbers(), 0
    n, places, _ = read_text(TEXT, known)
    bad = faults(TEXT, known) + chance_missing(known)
    print('1. to 3. %d numbers written in theory/, against %d measured ones.\n   Masses, couplings, and units at '
          'which borrowed results were computed:' % (n, len(known[0])))
    for move in dict.fromkeys(ORIGINS.values()):
        here = ['%s %s' % (who, ', '.join(dict.fromkeys(tokens)))
                for (who, m), tokens in places.items() if m == move]
        if here:
            print(textwrap.fill('tested by the move "%s": %s' % (move, '; '.join(here)), 118, initial_indent=' '*5,
                                subsequent_indent=' '*9, break_long_words=False, break_on_hyphens=False))
    print('   Agreements by chance, with place and value:')
    for (place, number), why in CHANCE.items():
        print('     %s %s: %s' % (place, number, why))
    for fault in bad:
        print('   FAIL ' + fault)
    failed += len(bad)
    print('4. Each of these moved by 10%, with the borrowed results rewritten. The largest change of any '
          'value of ours:')
    _, base = theory()
    for what, how, limit in MOVES:
        _, new = theory(**how)
        left = ('later S8', 'later forest_power', 'later forest_slope') if what.endswith('*') else ()
        largest = max((k for k in base if base[k] and k not in left), key=lambda k: abs(new[k]/base[k] - 1))
        x = abs(new[largest]/base[largest] - 1)
        failed += not x < limit
        print('   %-4s %-76s %.1e (%s)' % ('ok' if x < limit else 'FAIL', what, x, largest))
    print('   * except the clustering of matter, which uses a fit in densities of its own, tested by the move '
          'of these densities')
    print('5. Controls: a measured number put into theory/ on purpose. The test must find each:')
    for what, name, old, new in CONTROLS:
        assert TEXT[name].count(old) == 1, old
        found = [x for x in faults(dict(TEXT, **{name: TEXT[name].replace(old, new)}), known) if x not in bad]
        failed += not found
        print('   %-4s %-52s %s' % ('ok' if found else 'FAIL', what, found[0] if found else 'NOT FOUND'))
    print('\n%s (%.0f s)' % ('FAILED: %d faults.' % failed if failed else 'NO MEASURED NUMBER ENTERS THE THEORY.',
                             time.time() - begin))
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
