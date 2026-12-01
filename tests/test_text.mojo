# Unicode categories and from_regex. Ported in spirit from
# hypothesis/tests/cover/test_simple_characters.py and test_regex.py.
# (Split from test_strategies.mojo to keep each file's compile small.)

from std.testing import TestSuite, assert_equal, assert_true, assert_false

from proptest import *
from proptest.internal.charmap import category_intervals, as_general_categories


def fast() -> Settings:
    return Settings(database=None, max_examples=200)


# --- Unicode categories (hypothesis/tests/cover/test_simple_characters.py) ---


def _first_cp(c: String) -> UInt32:
    for cp in c.codepoints():
        return cp.to_u32()
    return 0


def _category_of(c: String) raises -> String:
    var cp = _first_cp(c)
    for cat in ["Lu", "Ll", "Nd", "Zs", "Po"]:
        if cp in category_intervals([String(cat)]):
            return String(cat)
    return "other"


def test_characters_categories() raises:
    def upper_or_digit(c: String) raises:
        var cat = _category_of(c)
        assert_true(cat == "Lu" or cat == "Nd", String(repr(c), " is ", cat))

    given(characters(categories=["Lu", "Nd"]), upper_or_digit, fast())

    def letter(c: String) raises:
        var cp = _first_cp(c)
        assert_true(cp in category_intervals(as_general_categories(["L"])))

    given(characters(categories=["L"]), letter, fast())

    def no_letters(c: String) raises:
        var cp = _first_cp(c)
        assert_false(cp in category_intervals(as_general_categories(["L"])))

    given(characters(exclude_categories=["L"]), no_letters, fast())


def test_characters_codec_and_errors() raises:
    def latin1(c: String) raises:
        assert_true(_first_cp(c) <= 255)

    given(characters(codec="latin-1"), latin1, fast())
    var raised = False
    try:
        _ = characters(categories=["Xx"])
    except e:
        raised = "not a Unicode category" in String(e)
    assert_true(raised)
    raised = False
    try:
        _ = characters(categories=["L"], exclude_categories=["N"])
    except e:
        raised = "at most one" in String(e)
    assert_true(raised)


def test_minimal_digit_is_zero() raises:
    def any_c(c: String) -> Bool:
        return True

    assert_equal(find(characters(categories=["Nd"]), any_c), "0")


# --- from_regex (hypothesis/tests/cover/test_regex.py) ---


def _all_in(s: String, alphabet: String) -> Bool:
    for c in s.codepoints():
        var found = False
        for a in alphabet.codepoints():
            if a == c:
                found = True
        if not found:
            return False
    return True


def test_regex_fullmatch_classes_and_repeats() raises:
    def prop(s: String) raises:
        var n = len(s.codepoints())
        assert_true(n >= 2 and n <= 4, repr(s))
        assert_true(_all_in(s, "abcxyz"), repr(s))

    given(from_regex("[a-c]{1,2}[x-z]{1,2}", fullmatch=True), prop, fast())


def test_regex_alternation_and_groups() raises:
    def prop(s: String) raises:
        assert_true(
            s == "foofoo" or s == "foobar" or s == "barfoo" or s == "barbar",
            repr(s),
        )

    given(from_regex("(foo|bar){2}", fullmatch=True), prop, fast())


def test_regex_digits_are_unicode_digits() raises:
    def prop(s: String) raises:
        assert_equal(len(s.codepoints()), 3)
        for c in s.codepoints():
            assert_true(c.to_u32() in category_intervals(["Nd"]))

    given(from_regex("\\d{3}", fullmatch=True), prop, fast())


def test_regex_search_pads_unless_anchored() raises:
    def contains(s: String) -> Bool:
        return s != "abc"

    # unanchored: the match can be surrounded by other text
    var padded = find(from_regex("abc"), contains)
    assert_true("abc" in padded, repr(padded))

    def anchored(s: String) raises:
        assert_true(s == "abc" or s == "abc\n", repr(s))

    given(from_regex("^abc$"), anchored, fast())

    def strict(s: String) raises:
        assert_equal(s, "abc")

    given(from_regex("\\Aabc\\Z"), strict, fast())


def test_regex_ignore_case_and_negated_class() raises:
    def ci(s: String) raises:
        assert_equal(s.lower(), "hi")

    given(from_regex("(?i)hi", fullmatch=True), ci, fast())

    def not_lower(s: String) raises:
        for c in s.codepoints():
            assert_false(
                c.to_u32() >= UInt32(ord("a"))
                and c.to_u32() <= UInt32(ord("z"))
            )

    given(from_regex("[^a-z]+", fullmatch=True), not_lower, fast())


def test_regex_shrinks() raises:
    def any_s(s: String) -> Bool:
        return True

    assert_equal(
        find(from_regex("[a-z]+@[a-z]+\\.(com|org)", fullmatch=True), any_s),
        "a@a.com",
    )


def test_regex_unsupported_syntax_raises() raises:
    for pat in ["(a)\\1", "(?=a)b", "a\\bb", "a^b", "(abc"]:
        var raised = False
        try:
            _ = from_regex(pat)
        except e:
            raised = "InvalidArgument" in String(e)
        assert_true(raised, pat)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
